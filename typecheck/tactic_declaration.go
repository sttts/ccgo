package typecheck

import (
	"fmt"
	"go/token"
	"slices"
	"strconv"

	"github.com/sttts/ccgo/parser"
	"github.com/sttts/ccgo/tactic"
)

type tacticDefinition struct {
	node                 *parser.TacticDecl
	env                  environment
	categories           []tactic.Category
	host                 *tactic.Implementation
	hostPath, hostExport string
}

func category(expr parser.Expr) tactic.Category {
	if ident, ok := expr.(*parser.Ident); ok {
		return tactic.Category(ident.Name)
	}
	if call, ok := expr.(*parser.Call); ok && len(call.Args) == 1 {
		if name, ok := call.Function.(*parser.Ident); ok && name.Name == "List" {
			return tactic.List(category(call.Args[0]))
		}
	}
	return ""
}
func (c *checker) tacticDeclaration(node *parser.TacticDecl, env environment) (environment, Status) {
	definition := &tacticDefinition{node: node, env: env}
	state := Checked
	params := map[string]tactic.Category{}
	for _, p := range node.Params {
		cat := category(p.Type)
		if !tactic.ValidCategory(cat) {
			c.error(p.Type.Range(), "tactic-category", "unknown metalevel category; expected Binder, Term, TypeExpr, Tactics, String, Bool, Nat or List(A)")
			state = Invalid
		}
		if p.Name == nil || p.Name.Name == "_" {
			c.error(p.Range(), "tactic-parameter", "a tactic parameter needs a name")
			state = Invalid
			continue
		}
		if _, exists := params[p.Name.Name]; exists {
			c.error(p.Name.Range(), "duplicate-name", "duplicate tactic parameter "+p.Name.Name)
			state = Invalid
		}
		params[p.Name.Name] = cat
		definition.categories = append(definition.categories, cat)
	}
	if node.Binding != nil {
		binding := node.Binding
		intrinsic := false
		switch f := binding.Function.(type) {
		case *parser.Selector:
			if name, ok := f.Value.(*parser.Ident); ok {
				b := env.lookup(name.Name)
				intrinsic = b != nil && b.pkg != nil && b.importPath == "ccgo/goccgo" && f.Field.Name == "Bind"
			}
		case *parser.Ident:
			b := env.lookup(f.Name)
			intrinsic = b != nil && b.imported && b.importPath == "ccgo/goccgo" && b.Name == "Bind"
		}
		if !intrinsic || len(binding.Args) != 2 {
			c.error(binding.Range(), "tactic-binding", "extern tactic requires goccgo.Bind with two string literals and import \"ccgo/goccgo\"")
			state = Invalid
		} else {
			values := make([]string, 2)
			for i, expr := range binding.Args {
				literal, ok := expr.(*parser.Literal)
				if !ok || literal.Kind != token.STRING {
					c.error(expr.Range(), "tactic-binding", "GoCCGo binding arguments must be string literals")
					state = Invalid
					continue
				}
				values[i], _ = strconv.Unquote(literal.Text)
				if values[i] == "" {
					c.error(expr.Range(), "tactic-binding", "GoCCGo binding names cannot be empty")
					state = Invalid
				}
			}
			definition.hostPath, definition.hostExport = values[0], values[1]
			if impl, found := c.options.Registry.Lookup(values[0], values[1]); found {
				if !slices.Equal(impl.Parameters, definition.categories) {
					c.error(binding.Range(), "tactic-schema", "registered GoCCGo signature differs from the extern declaration")
					state = Invalid
				}
				definition.host = &impl
			}
		}
	} else if err := validateTacticBlock(node.Body, env, params); err != nil {
		c.error(node.Range(), "tactic-definition", err.Error())
		state = Invalid
	}
	if env.current(node.Name.Name) {
		c.error(node.Name.Range(), "duplicate-name", "duplicate definition "+node.Name.Name)
		state = Invalid
	} else {
		env = env.add(&symbol{variable: variable{ID: c.fresh(), Name: node.Name.Name, Type: primitive("tactic")}, tactic: definition, status: state, typeState: Checked, span: node.Name.Range(), frame: env.frame})
	}
	c.info(node.Name, primitive("tactic"), state, env)
	c.info(node, primitive("tactic"), state, env)
	return env, state
}
func validateTacticBlock(block *parser.TacticBlock, env environment, params map[string]tactic.Category) error {
	for _, command := range block.Commands {
		if command.Invalid {
			return failure("incomplete tactic command")
		}
		if _, hole := command.Name.(*parser.Hole); hole {
			continue
		}
		binding, name := resolveTactic(command.Name, env)
		schema, known := tacticPrelude[name]
		if binding != nil {
			known = binding.tactic != nil && binding.status == Checked
			if known {
				schema = tacticSchema{params: binding.tactic.categories}
			}
		}
		if !known {
			return failure("unknown or unavailable tactic %s", name)
		}
		if !schema.variadic && len(command.Args) != len(schema.params) {
			return failure("%s expects %d arguments, got %d", name, len(schema.params), len(command.Args))
		}
		for i, arg := range command.Args {
			cat := schema.category(i)
			if ident, ok := arg.Expr.(*parser.Ident); ok {
				if actual, formal := params[ident.Name]; formal {
					if actual != cat && !(cat == tactic.Term && (actual == tactic.BinderCategory || actual == tactic.TypeExpr)) {
						return failure("parameter %s has category %s, expected %s", ident.Name, actual, cat)
					}
					continue
				}
			}
			if cat == tactic.Tactics {
				by, ok := arg.Expr.(*parser.ByExpr)
				if !ok {
					return failure("%s expects a delayed by block", name)
				}
				if err := validateTacticBlock(by.Body, env, params); err != nil {
					return err
				}
			} else {
				s := &proofSession{owners: map[string]*syntaxFrame{}}
				if _, err := s.argument(arg.Expr, cat, &syntaxFrame{}); err != nil {
					return err
				}
			}
		}
	}
	return nil
}

func (s *proofSession) host(definition *tacticDefinition, args []tacticArgument) error {
	impl := definition.host
	if impl == nil || !slices.Contains(impl.Targets, tactic.CurrentTarget()) {
		return &tacticError{message: fmt.Sprintf("GoCCGo tactic %s:%s is not linked for %s; build with a matching static registry", definition.hostPath, definition.hostExport, tactic.CurrentTarget()), interrupted: true}
	}
	values := make([]tactic.Value, len(args))
	for i, arg := range args {
		values[i] = s.hostValue(arg)
	}
	driver := &hostDriver{session: s}
	ctx := tactic.NewContext(driver)
	defer ctx.Close()
	return impl.Handler(ctx, tactic.NewArguments(values))
}
func (s *proofSession) hostValue(arg tacticArgument) tactic.Value {
	mark := s.c.fresh()
	s.hostScopes[mark] = arg.syntax.frame
	v := tactic.Value{Category: arg.category, Source: arg.syntax.text, Binder: arg.binder, Expr: tactic.ScopedSyntax(arg.syntax.expr, mark), Text: arg.text, Boolean: arg.boolean, Number: arg.number, Block: arg.block}
	for _, item := range arg.items {
		v.Items = append(v.Items, s.hostValue(item))
	}
	return v
}

type hostDriver struct {
	session *proofSession
}

func (d *hostDriver) Execute(name string, values ...tactic.Value) error {
	s := d.session
	return s.transaction(func() error {
		if name == "checkpoint" {
			return nil
		}
		schema, known := tacticPrelude[name]
		if name == "run" {
			schema, known = tacticSchema{params: []tactic.Category{tactic.Tactics}}, true
		}
		if !known || !schema.variadic && len(values) != len(schema.params) {
			return failure("invalid host operation %s", name)
		}
		args := make([]tacticArgument, len(values))
		for i, v := range values {
			cat := schema.category(i)
			if cat != v.Category {
				return failure("invalid host argument category %s, expected %s", v.Category, cat)
			}
			expr, marks := v.Expr.Snapshot()
			q := quotedSyntax{expr: expr, frame: s.frame}
			for node, mark := range marks {
				if frame, known := s.hostScopes[mark]; known {
					s.quotations[node] = frame
					if node == expr {
						q.frame = frame
					}
				}
			}
			if cat == tactic.BinderCategory {
				if v.Binder.Key() == "" {
					return failure("invalid host Binder")
				}
				q.expr = &parser.Ident{Span: s.span, Name: v.Binder.Key(), DisplayName: v.Binder.Name()}
				if _, exists := s.owners[v.Binder.Key()]; !exists {
					s.owners[v.Binder.Key()] = &syntaxFrame{}
				}
			}
			args[i] = tacticArgument{category: cat, syntax: q, binder: v.Binder, text: v.Text, boolean: v.Boolean, number: v.Number, block: v.Block}
			if by, ok := expr.(*parser.ByExpr); ok && cat == tactic.Tactics {
				args[i].block = by.Body
			}
			if cat == tactic.Tactics && args[i].block == nil {
				return failure("missing delayed tactic block")
			}
		}
		if name == "run" {
			return s.run(args[0].block, args[0].syntax.frame)
		}
		return s.builtin(name, args)
	})
}
func (d *hostDriver) Goals() ([]tactic.Goal, error) {
	s := d.session
	if err := s.tick(); err != nil {
		return nil, err
	}
	result := []tactic.Goal{}
	for _, g := range s.open(s.focus) {
		var bindings []tactic.Binding
		seen := map[string]bool{}
		for e := g.env.head; e != nil; e = e.parent {
			b := e.symbol
			if b.prelude || b.active || b.pkg != nil || b.tactic != nil || seen[b.Name] {
				continue
			}
			seen[b.Name] = true
			ref := tactic.NewBinder(b.Name)
			s.hostRefs[ref.Key()] = b
			bindings = append(bindings, tactic.Binding{Name: b.Name, Type: display(b.Type), Binder: ref})
		}
		goal, issued := s.hostGoals[g.ID]
		if !issued {
			goal = tactic.NewGoal(g.ID, g.label, display(g.Type), bindings)
			s.hostGoals[g.ID] = goal
		}
		goal = goal.WithState(g.label, display(g.Type), bindings)
		result = append(result, goal)
	}
	return result, nil
}
func (d *hostDriver) Focus(goal tactic.Goal, body func() error) error {
	return d.session.transaction(func() error {
		for _, g := range d.session.goals {
			if issued, found := d.session.hostGoals[g.ID]; found && goal.Same(issued) {
				return d.session.withFocus(g, body)
			}
		}
		return fmt.Errorf("goal handle belongs to a different session")
	})
}
