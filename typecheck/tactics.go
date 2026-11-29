package typecheck

import (
	"fmt"
	"slices"

	"github.com/sttts/ccgo/parser"
	"github.com/sttts/ccgo/tactic"
)

type tacticSchema struct {
	params   []tactic.Category
	variadic bool
}

func (schema tacticSchema) category(index int) tactic.Category {
	if schema.variadic {
		return schema.params[0]
	}
	return schema.params[index]
}

var tacticPrelude = map[string]tacticSchema{
	"intro":      {[]tactic.Category{tactic.BinderCategory}, true},
	"exact":      {[]tactic.Category{tactic.Term}, false},
	"refine":     {[]tactic.Category{tactic.Term}, false},
	"apply":      {[]tactic.Category{tactic.Term}, false},
	"have":       {[]tactic.Category{tactic.BinderCategory, tactic.TypeExpr, tactic.Term}, false},
	"show":       {[]tactic.Category{tactic.TypeExpr}, false},
	"assumption": {},
	"first":      {[]tactic.Category{tactic.Tactics}, true},
	"try":        {[]tactic.Category{tactic.Tactics}, false},
	"allGoals":   {[]tactic.Category{tactic.Tactics}, false},
	"focus":      {[]tactic.Category{tactic.String, tactic.Tactics}, false},
	"fail":       {[]tactic.Category{tactic.String}, false},
}

func (s *proofSession) invoke(command *parser.TacticCommand, frame *syntaxFrame) error {
	if command.Invalid {
		return failure("incomplete tactic command")
	}
	if h, ok := command.Name.(*parser.Hole); ok {
		return s.refine(tacticArgument{syntax: quotedSyntax{expr: h, frame: frame}}, false)
	}
	binding, name := resolveTactic(command.Name, frame.globals)
	var schema tacticSchema
	if binding != nil {
		if binding.tactic == nil || binding.status != Checked {
			return failure("%s is not an available checked tactic", name)
		}
		schema.params = binding.tactic.categories
		s.c.info(command.Name, binding.Type, Checked, s.goalEnvironment())
		s.c.result.Infos[len(s.c.result.Infos)-1].Definition = &binding.span
		if selected, qualified := command.Name.(*parser.Selector); qualified {
			s.c.info(selected.Field, binding.Type, Checked, s.goalEnvironment())
			s.c.result.Infos[len(s.c.result.Infos)-1].Definition = &binding.span
		}
	} else {
		var found bool
		schema, found = tacticPrelude[name]
		if !found {
			return failure("unknown tactic %s", name)
		}
	}
	if !schema.variadic && len(command.Args) != len(schema.params) {
		return failure("%s expects %d arguments, got %d", name, len(schema.params), len(command.Args))
	}
	args := make([]tacticArgument, len(command.Args))
	for i, syntax := range command.Args {
		category := schema.category(i)
		arg, err := s.argument(syntax.Expr, category, frame)
		if err != nil {
			return &tacticError{span: syntax.Range(), message: err.Error()}
		}
		if arg.syntax.text == "" {
			arg.syntax.text = syntax.Text
		}
		args[i] = arg
		if category == tactic.BinderCategory {
			s.c.info(syntax.Expr, primitive("Binder"), Checked, s.goalEnvironment())
		}
	}
	if binding == nil {
		return s.builtin(name, args)
	}
	definition := binding.tactic
	if definition.node.Binding != nil {
		return s.host(definition, args)
	}
	child := &syntaxFrame{globals: definition.env, args: map[string]tacticArgument{}}
	for i, param := range definition.node.Params {
		child.args[param.Name.Name] = args[i]
	}
	if err := s.run(definition.node.Body, child); err != nil {
		return fmt.Errorf("%s (defined at %s:%d): %w", name, definition.node.Start.Filename, definition.node.Start.Line, err)
	}
	return nil
}

func (s *proofSession) goalEnvironment() environment {
	if g := s.main(); g != nil {
		return g.env
	}
	if s.focus != nil {
		return s.focus.env
	}
	return environment{}
}
func resolveTactic(expr parser.Expr, env environment) (*symbol, string) {
	switch expr := expr.(type) {
	case *parser.Ident:
		for e := env.head; e != nil; e = e.parent {
			b := e.symbol
			if b.lookupName() == expr.Name && (b.frame == 0 || b.tactic != nil) {
				return b, expr.Name
			}
		}
		return nil, expr.Name
	case *parser.Selector:
		if name, ok := expr.Value.(*parser.Ident); ok {
			binding, _ := resolveTactic(name, env)
			if binding != nil && binding.pkg != nil && exported(expr.Field.Name) {
				return binding.pkg.exports[expr.Field.Name], name.Name + "." + expr.Field.Name
			}
			return nil, name.Name + "." + expr.Field.Name
		}
	}
	return nil, "<invalid tactic name>"
}
func (s *proofSession) builtin(name string, args []tacticArgument) error {
	if err := s.tick(); err != nil {
		return err
	}
	switch name {
	case "intro":
		return s.intro(args)
	case "exact":
		return s.refine(args[0], true)
	case "refine":
		return s.refine(args[0], false)
	case "apply":
		return s.apply(args[0])
	case "have":
		return s.have(args)
	case "show":
		g := s.main()
		if g == nil {
			return failure("show needs an open goal")
		}
		v, err := s.elaborate(args[0], nil, true)
		if err != nil {
			return err
		}
		if v.status != Checked || !s.c.k.Equal(v.value, g.Type) {
			return failure("show requires a type definitionally equal to %s", display(g.Type))
		}
		g.presentation = v.value
		return nil
	case "assumption":
		g := s.main()
		if g == nil {
			return failure("assumption needs an open goal")
		}
		for e := g.env.head; e != nil; e = e.parent {
			binding := e.symbol
			if binding.prelude || binding.active || binding.pkg != nil || binding.tactic != nil || binding.status != Checked {
				continue
			}
			err := s.transaction(func() error {
				if !s.c.k.Equal(binding.Type, g.Type) {
					return failure("type mismatch")
				}
				return s.assign(g, binding.value)
			})
			if err == nil {
				return nil
			}
			if interrupted(err) {
				return err
			}
		}
		return failure("no assumption has type %s", display(g.Type))
	case "first", "try":
		if len(args) == 0 {
			return failure("first requires an alternative")
		}
		var last error
		for _, arg := range args {
			last = s.transaction(func() error { return s.run(arg.block, arg.syntax.frame) })
			if last == nil {
				return nil
			}
			if interrupted(last) {
				return last
			}
		}
		if name == "try" {
			return nil
		}
		return last
	case "allGoals":
		goals := slices.Clone(s.open(s.focus))
		for _, goal := range goals {
			if goal.Value != nil {
				continue
			}
			if err := s.withFocus(goal, func() error { return s.run(args[0].block, args[0].syntax.frame) }); err != nil {
				return err
			}
		}
		return nil
	case "focus":
		var selected *proofGoal
		for _, goal := range s.open(s.focus) {
			if goal.label != args[0].text {
				continue
			}
			if selected != nil {
				return failure("ambiguous goal label %q", args[0].text)
			}
			selected = goal
		}
		if selected == nil {
			return failure("no open goal labelled %q", args[0].text)
		}
		return s.withFocus(selected, func() error { return s.run(args[1].block, args[1].syntax.frame) })
	case "fail":
		return failure("%s", args[0].text)
	}
	return failure("unknown tactic %s", name)
}
func (s *proofSession) withFocus(goal *proofGoal, body func() error) error {
	if goal == nil || goal.Value != nil || !goal.descends(s.focus) {
		return failure("stale or out-of-focus goal")
	}
	old := s.focus
	s.focus = goal
	defer func() { s.focus = old }()
	return body()
}

func (s *proofSession) intro(args []tacticArgument) error {
	g := s.main()
	if g == nil {
		return failure("intro needs an open goal")
	}
	typ, ok := s.c.k.Reduce(g.Type).(*functionType)
	if !ok {
		return failure("intro requires a function goal, got %s", display(g.Type))
	}
	if len(args) != len(typ.Params) {
		return failure("intro expects all %d parameters of one argument list, got %d", len(typ.Params), len(args))
	}
	params := make([]parameter, len(args))
	inner := g.env
	inner.frame = s.c.fresh()
	replacements := map[uint64]term{}
	seen := map[string]bool{}
	for i, arg := range args {
		b := arg.binder
		if b.Name() != "_" && inner.lookup(b.Key()) != nil {
			return failure("binder %s has already been introduced", b.Name())
		}
		if b.Name() != "_" && seen[b.Name()] {
			return failure("duplicate intro binder %s", b.Name())
		}
		seen[b.Name()] = true
		params[i] = parameter{ID: s.c.fresh(), Name: b.Name(), Type: s.c.k.Substitute(typ.Params[i].Type, replacements)}
		if b.Name() != "_" {
			inner = inner.add(&symbol{variable: params[i], key: b.Key(), value: params[i], status: Checked, typeState: Checked, span: arg.syntax.expr.Range(), frame: inner.frame})
		}
		replacements[typ.Params[i].ID] = params[i]
	}
	result := s.c.k.Substitute(typ.Result, replacements)
	body := s.newGoal(s.span, result, inner, g, "body")
	return s.assign(g, &functionValue{Type: s.c.functionType(params, result), Body: goalRef(body)})
}
func (s *proofSession) refine(arg tacticArgument, exact bool) error {
	g := s.main()
	if g == nil {
		return failure("there is no open goal")
	}
	before := len(s.goals)
	v, err := s.elaborate(arg, g.Type, false)
	if err != nil {
		return err
	}
	if exact {
		for _, goal := range s.goals[before:] {
			if goal.Value == nil {
				return failure("exact leaves a new open goal; use refine(?) for an unfinished step")
			}
		}
	}
	return s.assign(g, v.value)
}
func (s *proofSession) elaborate(arg tacticArgument, expected term, isType bool) (judgment, error) {
	g := s.main()
	if g == nil {
		return bad(), failure("there is no open goal")
	}
	expr, env, err := s.prepare(arg.syntax, g.env)
	if err != nil {
		return bad(), err
	}
	before := len(s.c.result.Diagnostics)
	previous := s.frame
	s.frame = arg.syntax.frame
	defer func() { s.frame = previous }()
	var v judgment
	if isType {
		v = s.c.typeExpression(expr, env)
	} else if expected != nil {
		v = s.c.check(expr, expected, env)
	} else {
		v = s.c.infer(expr, env)
	}
	if s.c.k.Exhausted {
		return bad(), &tacticError{message: "kernel conversion budget exhausted", interrupted: true}
	}
	if v.status == Invalid || v.status == Blocked {
		message, span := "term could not be checked", expr.Range()
		if len(s.c.result.Diagnostics) > before {
			d := s.c.result.Diagnostics[before]
			message, span = d.Message, d.Span
		}
		return bad(), &tacticError{message: message, span: span}
	}
	return v, nil
}
func (s *proofSession) apply(arg tacticArgument) error {
	g := s.main()
	if g == nil {
		return failure("apply needs an open goal")
	}
	f, err := s.elaborate(arg, nil, false)
	if err != nil {
		return err
	}
	typ, ok := s.c.k.Reduce(f.typ).(*functionType)
	if !ok {
		if !s.c.k.Equal(f.typ, g.Type) {
			return failure("apply result %s does not match %s", display(f.typ), display(g.Type))
		}
		return s.assign(g, f.value)
	}
	metas := make([]*meta, len(typ.Params))
	values := make([]term, len(metas))
	replacements := map[uint64]term{}
	for i, p := range typ.Params {
		metas[i] = s.c.inferenceMeta(s.c.k.Substitute(p.Type, replacements), g.env)
		values[i], replacements[p.ID] = metas[i], metas[i]
	}
	if !s.c.k.Equal(s.c.k.Substitute(typ.Result, replacements), g.Type) {
		return failure("apply result does not match %s", display(g.Type))
	}
	for i, m := range metas {
		if m.Solution == nil {
			goal := s.newGoal(arg.syntax.expr.Range(), m.Type, g.env, g, typ.Params[i].Name)
			m.Solution = goalRef(goal)
		}
		m.Locked = true
	}
	return s.assign(g, &application{Function: f.value, Args: values})
}
func (s *proofSession) have(args []tacticArgument) error {
	g := s.main()
	if g == nil {
		return failure("have needs an open goal")
	}
	proposition, err := s.elaborate(args[1], nil, true)
	if err != nil {
		return err
	}
	if proposition.status != Checked || !s.c.k.Equal(proposition.typ, universe(0)) {
		return failure("have requires a checked proposition in Prop")
	}
	proof, err := s.elaborate(args[2], proposition.value, false)
	if err != nil {
		return err
	}
	b := args[0].binder
	if b.Name() != "_" && g.env.lookup(b.Key()) != nil {
		return failure("binder %s has already been introduced", b.Name())
	}
	param := parameter{ID: s.c.fresh(), Name: b.Name(), Type: proposition.value}
	inner := g.env
	inner.frame = s.c.fresh()
	if b.Name() != "_" {
		inner = inner.add(&symbol{variable: param, key: b.Key(), value: param, obligation: proof.value, status: Checked, typeState: Checked, span: args[0].syntax.expr.Range(), frame: inner.frame})
	}
	continuation := s.newGoal(s.span, g.Type, inner, g, "continuation")
	// Continue on the main proof before displaying its unfinished side proofs.
	g.children = append([]*proofGoal{continuation}, g.children[:len(g.children)-1]...)
	fn := &functionValue{Type: s.c.functionType([]parameter{param}, g.Type), Body: goalRef(continuation)}
	return s.assign(g, &application{Function: fn, Args: []term{proof.value}})
}
