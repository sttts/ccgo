package typecheck

import (
	"go/token"
	"reflect"
	"strconv"
	"strings"

	"github.com/sttts/ccgo/parser"
	"github.com/sttts/ccgo/tactic"
)

type quotedSyntax struct {
	expr  parser.Expr
	frame *syntaxFrame
	text  string
}
type syntaxFrame struct {
	globals environment
	args    map[string]tacticArgument
	parent  *syntaxFrame
}

func (frame *syntaxFrame) sees(owner *syntaxFrame) bool {
	for f := frame; f != nil; f = f.parent {
		if f == owner {
			return true
		}
	}
	return false
}

type tacticArgument struct {
	category tactic.Category
	syntax   quotedSyntax
	binder   tactic.Binder
	block    *parser.TacticBlock
	text     string
	boolean  bool
	number   uint64
	items    []tacticArgument
}

func (s *proofSession) argument(expr parser.Expr, category tactic.Category, frame *syntaxFrame) (tacticArgument, error) {
	if name, ok := expr.(*parser.Ident); ok && frame != nil {
		if arg, exists := frame.args[name.Name]; exists {
			if arg.category == category || category == tactic.Term && arg.category == tactic.TypeExpr {
				return arg, nil
			}
			if arg.category == tactic.BinderCategory && category == tactic.Term {
				return tacticArgument{category: category, syntax: quotedSyntax{expr: &parser.Ident{Span: name.Range(), Name: arg.binder.Key()}, frame: frame}}, nil
			}
			return tacticArgument{}, failure("argument %s has category %s, expected %s", name.Name, arg.category, category)
		}
	}
	arg := tacticArgument{category: category, syntax: quotedSyntax{expr: expr, frame: frame}}
	switch category {
	case tactic.BinderCategory:
		ident, ok := expr.(*parser.Ident)
		if !ok {
			return arg, failure("expected a Binder name")
		}
		arg.binder = tactic.NewBinder(ident.Name)
		s.owners[arg.binder.Key()] = frame
	case tactic.Term, tactic.TypeExpr:
	case tactic.Tactics:
		block, ok := expr.(*parser.ByExpr)
		if !ok {
			return arg, failure("expected a delayed by { ... } block")
		}
		arg.block = block.Body
	case tactic.String:
		literal, ok := expr.(*parser.Literal)
		if !ok || literal.Kind != token.STRING {
			return arg, failure("expected a String literal")
		}
		arg.text, _ = strconv.Unquote(literal.Text)
	case tactic.Bool:
		ident, ok := expr.(*parser.Ident)
		if !ok || ident.Name != "true" && ident.Name != "false" {
			return arg, failure("expected true or false")
		}
		arg.boolean = ident.Name == "true"
	case tactic.Nat:
		literal, ok := expr.(*parser.Literal)
		if !ok || literal.Kind != token.INT {
			return arg, failure("expected a natural number literal")
		}
		var err error
		arg.number, err = strconv.ParseUint(literal.Text, 0, 64)
		if err != nil {
			return arg, failure("invalid natural number")
		}
	default:
		if !tactic.ValidCategory(category) {
			return arg, failure("unknown argument category %s", category)
		}
		call, ok := expr.(*parser.Call)
		if !ok {
			return arg, failure("expected list(...) for %s", category)
		}
		name, ok := call.Function.(*parser.Ident)
		if !ok || name.Name != "list" {
			return arg, failure("expected list(...) for %s", category)
		}
		element := tactic.Category(string(category)[5 : len(category)-1])
		for _, expr := range call.Args {
			item, err := s.argument(expr, element, frame)
			if err != nil {
				return arg, err
			}
			arg.items = append(arg.items, item)
		}
	}
	return arg, nil
}

// prepare makes a fresh syntax tree. Names in quoted arguments keep their source
// frame; private binders use unspellable keys and captured definitions use aliases.
func (s *proofSession) prepare(q quotedSyntax, env environment) (parser.Expr, environment, error) {
	if q.expr == nil {
		return nil, env, failure("missing term syntax")
	}
	if q.frame == nil {
		q.frame = s.frame
	}
	type renames map[string]tactic.Binder
	copyNames := func(names renames) renames {
		out := renames{}
		for name, b := range names {
			out[name] = b
		}
		return out
	}
	var clone func(reflect.Value, *syntaxFrame, renames) reflect.Value
	var rewrite func(parser.Expr, *syntaxFrame, renames) parser.Expr
	var signature func(*parser.FuncType, *syntaxFrame, renames) (*parser.FuncType, renames)
	newName := func(ident *parser.Ident, frame *syntaxFrame, names renames) *parser.Ident {
		if ident == nil {
			return nil
		}
		if ident.Name == "_" || strings.HasPrefix(ident.Name, "$") {
			copied := *ident
			return &copied
		}
		if arg, formal := frame.args[ident.Name]; formal && arg.category == tactic.BinderCategory {
			names[ident.Name] = arg.binder
			return &parser.Ident{Span: ident.Range(), Name: arg.binder.Key(), DisplayName: arg.binder.Name()}
		}
		b := tactic.NewBinder(ident.Name)
		names[ident.Name] = b
		s.owners[b.Key()] = frame
		return &parser.Ident{Span: ident.Range(), Name: b.Key(), DisplayName: ident.Name}
	}
	signature = func(node *parser.FuncType, frame *syntaxFrame, names renames) (*parser.FuncType, renames) {
		local := copyNames(names)
		result := *node
		result.Params = nil
		for _, p := range node.Params {
			p.Type = rewrite(p.Type, frame, local)
			p.Name = newName(p.Name, frame, local)
			result.Params = append(result.Params, p)
		}
		result.Result = rewrite(node.Result, frame, local)
		return &result, local
	}
	casePatterns := func(input []parser.Pattern, frame *syntaxFrame, names renames) ([]parser.Pattern, renames) {
		local := copyNames(names)
		patterns := make([]parser.Pattern, 0, len(input))
		var pattern func(parser.Pattern) parser.Pattern
		pattern = func(p parser.Pattern) parser.Pattern {
			switch p := p.(type) {
			case *parser.NamePattern:
				if binding := frame.globals.lookup(p.Name); binding != nil && binding.status == Checked {
					if _, constant := s.c.constantPattern(s.c.k.Reduce(binding.value), p.Range()); constant {
						copy := *p
						return &copy
					}
				}
				name := newName(&parser.Ident{Span: p.Range(), Name: p.Name}, frame, local)
				return &parser.NamePattern{Span: p.Range(), Name: name.Name, DisplayName: name.DisplayName}
			case *parser.ConstructorPattern:
				copy := *p
				copy.Type = rewrite(p.Type, frame, names)
				copy.Elements = nil
				for _, element := range p.Elements {
					element.Value = pattern(element.Value)
					copy.Elements = append(copy.Elements, element)
				}
				return &copy
			}
			return p
		}
		for _, p := range input {
			patterns = append(patterns, pattern(p))
		}
		return patterns, local
	}
	rewrite = func(expr parser.Expr, frame *syntaxFrame, names renames) parser.Expr {
		if expr == nil {
			return nil
		}
		s.nodes++
		if s.nodes > s.limits.Nodes && s.limits.Nodes > 0 {
			s.abort = &tacticError{message: "generated syntax limit exceeded", interrupted: true}
			return &parser.Hole{Span: expr.Range()}
		}
		if captured, marked := s.quotations[expr]; marked && captured != frame {
			return rewrite(expr, captured, renames{})
		}
		switch node := expr.(type) {
		case *parser.Ident:
			if strings.HasPrefix(node.Name, "$") {
				if binding := s.hostRefs[node.Name]; binding != nil && env.allowed()[binding.ID] {
					alias := *binding
					alias.key, alias.prelude = node.Name, true
					env = env.add(&alias)
				}
				copy := *node
				return &copy
			}
			if b, found := names[node.Name]; found {
				return &parser.Ident{Span: node.Range(), Name: b.Key(), DisplayName: b.Name()}
			}
			if frame != nil {
				if arg, exists := frame.args[node.Name]; exists {
					if arg.category == tactic.BinderCategory {
						return &parser.Ident{Span: node.Range(), Name: arg.binder.Key(), DisplayName: arg.binder.Name()}
					}
					if arg.category == tactic.Term || arg.category == tactic.TypeExpr {
						return rewrite(arg.syntax.expr, arg.syntax.frame, renames{})
					}
				}
				for e := env.head; e != nil; e = e.parent {
					if e.symbol.Name == node.Name && e.symbol.key != "" && frame.sees(s.owners[e.symbol.key]) {
						return &parser.Ident{Span: node.Range(), Name: e.symbol.key, DisplayName: node.Name}
					}
				}
				if captured := frame.globals.lookup(node.Name); captured != nil && !captured.prelude {
					alias := *captured
					alias.key = tactic.NewBinder(node.Name).Key()
					alias.prelude = true
					env = env.add(&alias)
					return &parser.Ident{Span: node.Range(), Name: alias.key, DisplayName: node.Name}
				}
			}
			copy := *node
			return &copy
		case *parser.Selector:
			copy := *node
			field := *node.Field
			copy.Field = &field
			copy.Value = rewrite(node.Value, frame, names)
			return &copy
		case *parser.CompositeLiteral:
			copy := *node
			copy.Type = rewrite(node.Type, frame, names)
			copy.Elements = nil
			for _, element := range node.Elements {
				element.Value = rewrite(element.Value, frame, names)
				copy.Elements = append(copy.Elements, element)
			}
			return &copy
		case *parser.StructType:
			copy := *node
			copy.Fields = nil
			local := copyNames(names)
			for _, field := range node.Fields {
				field.Type = rewrite(field.Type, frame, local)
				field.Names = append([]*parser.Ident(nil), field.Names...)
				for i, name := range field.Names {
					field.Names[i] = newName(name, frame, local)
				}
				copy.Fields = append(copy.Fields, field)
			}
			return &copy
		case *parser.FuncLiteral:
			copy := *node
			sig, local := signature(node.Signature, frame, names)
			copy.Signature = sig
			copy.Body = clone(reflect.ValueOf(node.Body), frame, local).Interface().(*parser.Block)
			return &copy
		case *parser.FuncType:
			sig, _ := signature(node, frame, names)
			return sig
		case *parser.ByExpr:
			// Native lambda binders shadow metalevel parameters in nested proofs.
			child := &syntaxFrame{globals: frame.globals, args: map[string]tacticArgument{}, parent: frame}
			for name, arg := range frame.args {
				child.args[name] = arg
			}
			for name, binder := range names {
				child.args[name] = tacticArgument{category: tactic.BinderCategory, binder: binder}
			}
			copy := *node
			s.quotations[&copy] = child
			return &copy
		}
		return clone(reflect.ValueOf(expr), frame, names).Interface().(parser.Expr)
	}
	clone = func(v reflect.Value, frame *syntaxFrame, names renames) reflect.Value {
		if !v.IsValid() {
			return v
		}
		if v.Kind() == reflect.Pointer && !v.IsNil() {
			switch node := v.Interface().(type) {
			case *parser.AssignStmt:
				copy := *node
				copy.Right = nil
				copy.Left = nil
				for _, value := range node.Right {
					copy.Right = append(copy.Right, rewrite(value, frame, names))
				}
				for _, value := range node.Left {
					if name, ok := value.(*parser.Ident); ok && node.Op == token.DEFINE {
						if _, exists := names[name.Name]; !exists {
							copy.Left = append(copy.Left, newName(name, frame, names))
							continue
						}
					}
					copy.Left = append(copy.Left, rewrite(value, frame, names))
				}
				return reflect.ValueOf(&copy)
			case *parser.ForStmt:
				copy := *node
				local := copyNames(names)
				if node.Init != nil {
					copy.Init = clone(reflect.ValueOf(node.Init), frame, local).Interface().(parser.Stmt)
				}
				copy.Condition = rewrite(node.Condition, frame, local)
				if node.Post != nil {
					copy.Post = clone(reflect.ValueOf(node.Post), frame, local).Interface().(parser.Stmt)
				}
				copy.Body = clone(reflect.ValueOf(node.Body), frame, local).Interface().(*parser.Block)
				return reflect.ValueOf(&copy)
			case *parser.Block:
				copy := *node
				copy.Statements = nil
				local := copyNames(names)
				for _, stmt := range node.Statements {
					copy.Statements = append(copy.Statements, clone(reflect.ValueOf(stmt), frame, local).Interface().(parser.Stmt))
				}
				return reflect.ValueOf(&copy)
			case *parser.VarDecl:
				copy := *node
				copy.Type = rewrite(node.Type, frame, names)
				copy.Values = nil
				copy.Names = nil
				for _, value := range node.Values {
					copy.Values = append(copy.Values, rewrite(value, frame, names))
				}
				for _, name := range node.Names {
					copy.Names = append(copy.Names, newName(name, frame, names))
				}
				return reflect.ValueOf(&copy)
			case *parser.TypeDecl:
				copy := *node
				copy.Name = newName(node.Name, frame, names)
				sig, local := signature(&parser.FuncType{Params: node.Params, Result: node.Type}, frame, names)
				copy.Params, copy.Type = sig.Params, sig.Result
				copy.Universe = rewrite(node.Universe, frame, local)
				return reflect.ValueOf(&copy)
			case *parser.FuncDecl:
				copy := *node
				if name, ok := node.Name.(*parser.Ident); ok {
					copy.Name = newName(name, frame, names)
				}
				copy.Signature, names = signature(node.Signature, frame, names)
				copy.Body = clone(reflect.ValueOf(node.Body), frame, names).Interface().(*parser.Block)
				return reflect.ValueOf(&copy)
			}
		}
		switch node := v.Interface().(type) {
		case parser.ExprCase:
			patterns, local := casePatterns(node.Patterns, frame, names)
			node.Patterns = patterns
			node.Value = rewrite(node.Value, frame, local)
			return reflect.ValueOf(node)
		case parser.Case:
			patterns, local := casePatterns(node.Patterns, frame, names)
			node.Patterns = patterns
			statements := make([]parser.Stmt, 0, len(node.Statements))
			for _, stmt := range node.Statements {
				statements = append(statements, clone(reflect.ValueOf(stmt), frame, local).Interface().(parser.Stmt))
			}
			node.Statements = statements
			return reflect.ValueOf(node)
		}
		if v.Type() == reflect.TypeOf(parser.Span{}) && v.Interface().(parser.Span).Start.Filename == "" {
			return reflect.ValueOf(s.span)
		}
		if v.Kind() == reflect.Interface {
			if v.IsNil() {
				return reflect.Zero(v.Type())
			}
			out := reflect.New(v.Type()).Elem()
			if expr, ok := v.Interface().(parser.Expr); ok {
				out.Set(reflect.ValueOf(rewrite(expr, frame, names)))
			} else {
				out.Set(clone(v.Elem(), frame, names))
			}
			return out
		}
		switch v.Kind() {
		case reflect.Pointer:
			if v.IsNil() {
				return reflect.Zero(v.Type())
			}
			out := reflect.New(v.Type().Elem())
			out.Elem().Set(clone(v.Elem(), frame, names))
			return out
		case reflect.Struct:
			out := reflect.New(v.Type()).Elem()
			for i := 0; i < v.NumField(); i++ {
				out.Field(i).Set(clone(v.Field(i), frame, names))
			}
			return out
		case reflect.Slice:
			if v.IsNil() {
				return reflect.Zero(v.Type())
			}
			out := reflect.MakeSlice(v.Type(), v.Len(), v.Len())
			for i := 0; i < v.Len(); i++ {
				out.Index(i).Set(clone(v.Index(i), frame, names))
			}
			return out
		}
		return v
	}
	expr := rewrite(q.expr, q.frame, renames{})
	if err := s.tick(); err != nil {
		return nil, env, err
	}
	return expr, env, nil
}
