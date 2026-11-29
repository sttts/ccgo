package typecheck

import (
	"fmt"
	"go/token"

	"github.com/sttts/ccgo/parser"
)

func (c *checker) call(node *parser.Call, env environment) judgment {
	if ident, ok := node.Function.(*parser.Ident); ok {
		if binding := env.lookup(ident.Name); binding != nil && binding.prelude && (ident.Name == "Type" || ident.Name == "Sort") {
			c.info(ident, binding.Type, Checked, env)
			return c.universeCall(node, ident.Name, env)
		}
	}
	var function judgment
	self := false
	if ident, ok := node.Function.(*parser.Ident); ok && c.recursive != nil {
		if binding := env.lookup(ident.Name); binding != nil && binding.active && binding.ID == c.recursive.self {
			self = true
			function = judgment{value: binding.variable, typ: binding.Type, status: Checked}
			c.info(ident, binding.Type, Checked, env)
		}
	}
	if !self {
		function = c.infer(node.Function, env)
	}
	signature, ok := c.k.Reduce(function.typ).(*functionType)
	if !ok {
		for _, arg := range node.Args {
			c.infer(arg, env)
		}
		if function.status == Checked {
			c.error(node.Function.Range(), "not-callable", "cannot call a value of "+display(function.typ))
			return bad()
		}
		return judgment{value: unknown{}, typ: unknown{}, status: function.status}
	}

	// Go expands a multiple-valued call only when it supplies the whole argument list.
	args := node.Args
	var prechecked []judgment
	if len(args) == 1 && isCall(args[0]) {
		prechecked = c.expand(c.infer(args[0], env))
		args = make([]parser.Expr, len(prechecked))
		for i := range args {
			args[i] = node.Args[0]
		}
	}
	missing := len(signature.Params) - len(args)
	if missing < 0 {
		missing = -1
	} else {
		for i := 0; i < missing; i++ {
			if _, ok := c.k.SortLevel(signature.Params[i].Type); !ok && !isLevel(signature.Params[i].Type) {
				missing = -1
				break
			}
		}
	}
	if missing < 0 {
		if prechecked == nil {
			for _, arg := range args {
				c.infer(arg, env)
			}
		}
		c.error(node.Range(), "arity", fmt.Sprintf("expected %d arguments in one call, got %d", len(signature.Params), len(args)))
		return bad()
	}
	state := function.status
	values := make([]term, len(signature.Params))
	substitutions := make(map[uint64]term, len(values))
	var inferred []*meta
	for i, param := range signature.Params {
		expected := c.k.Substitute(param.Type, substitutions)
		if i < missing {
			m := &meta{ID: c.fresh(), Type: expected, Allowed: env.allowed()}
			values[i] = m
			inferred = append(inferred, m)
		} else {
			index := i - missing
			var arg judgment
			if prechecked != nil {
				arg = c.constrain(prechecked[index], expected, args[index])
			} else if isLevel(expected) {
				arg = c.levelExpression(args[index], env)
			} else {
				arg = c.check(args[index], expected, env)
			}
			values[i], state = arg.value, combine(state, arg.status)
		}
		substitutions[param.ID] = values[i]
	}
	for _, m := range inferred {
		if m.Solution == nil {
			if state == Checked {
				c.error(node.Range(), "cannot-infer", "cannot infer an omitted type argument; supply it explicitly")
				state = Invalid
			}
		}
		m.Locked = true
	}
	if self && state == Checked {
		c.recursive.used = true
		for i, root := range c.recursive.parameters {
			if c.recursive.candidates[root] && !c.descends(values[i], root, env) {
				delete(c.recursive.candidates, root)
			}
		}
		if len(c.recursive.candidates) == 0 {
			c.error(node.Range(), "non-structural-recursion", "recursive call is not on a structurally smaller argument")
			state = Invalid
		}
	}
	return judgment{value: &application{Function: function.value, Args: values}, typ: c.k.Substitute(signature.Result, substitutions), status: state}
}

func isCall(expr parser.Expr) bool {
	if paren, ok := expr.(*parser.ParenExpr); ok {
		return isCall(paren.Value)
	}
	_, ok := expr.(*parser.Call)
	return ok
}

func (c *checker) universeCall(node *parser.Call, name string, env environment) judgment {
	if len(node.Args) != 1 {
		for _, arg := range node.Args {
			c.infer(arg, env)
		}
		c.error(node.Range(), "arity", name+" expects one universe level")
		return bad()
	}
	level := c.levelExpression(node.Args[0], env)
	if level.status != Checked {
		return judgment{value: unknown{}, typ: unknown{}, status: level.status}
	}
	value := level.value
	if name == "Type" {
		value = &levelPlus{Base: value, Offset: 1}
	}
	sort := c.k.SortTerm(value)
	return judgment{value: sort, typ: c.k.TypeOf(sort), status: Checked}
}

func (c *checker) unary(node *parser.UnaryExpr, env environment) judgment {
	expected := primitive("int")
	if node.Op == token.NOT {
		expected = "bool"
	}
	value := c.check(node.Value, expected, env)
	return judgment{value: &operation{Op: node.Op, Args: []term{value.value}, Type: expected}, typ: expected, status: value.status}
}

func (c *checker) binary(node *parser.BinaryExpr, env environment, expected term) judgment {
	allowed := []primitive{"int"}
	comparison := false
	switch node.Op {
	case token.ADD:
		allowed = []primitive{"int", "string"}
	case token.SUB, token.MUL, token.AND, token.OR, token.XOR, token.AND_NOT:
	case token.LAND, token.LOR:
		allowed = []primitive{"bool"}
	case token.EQL, token.NEQ:
		allowed, comparison = []primitive{"int", "string", "bool"}, true
	case token.LSS, token.LEQ, token.GTR, token.GEQ:
		allowed, comparison = []primitive{"int", "string"}, true
	default:
		c.infer(node.Left, env)
		c.infer(node.Right, env)
		c.error(node.Range(), "unsupported-operator", "operator "+node.Op.String()+" requires totality rules that are not implemented yet")
		return bad()
	}
	accepts := func(t primitive) bool {
		for _, candidate := range allowed {
			if candidate == t {
				return true
			}
		}
		return false
	}
	var operandType term
	if len(allowed) == 1 {
		operandType = allowed[0]
	} else if !comparison {
		if typ, ok := c.k.Reduce(expected).(primitive); ok && accepts(typ) {
			operandType = typ
		}
	}
	var left, right judgment
	if operandType != nil {
		left, right = c.check(node.Left, operandType, env), c.check(node.Right, operandType, env)
	} else {
		left, right = c.infer(node.Left, env), c.infer(node.Right, env)
		if typ, ok := c.k.Reduce(left.typ).(primitive); ok && accepts(typ) {
			operandType = typ
		} else if typ, ok := c.k.Reduce(right.typ).(primitive); ok && accepts(typ) {
			operandType = typ
		}
		if operandType != nil {
			left, right = c.constrain(left, operandType, node.Left), c.constrain(right, operandType, node.Right)
		}
	}
	state := combine(left.status, right.status)
	if operandType == nil {
		operandType = unknown{}
		if state == Checked {
			c.error(node.Range(), "operator-type", "operator "+node.Op.String()+" does not accept "+display(left.typ)+" and "+display(right.typ))
			state = Invalid
		}
	}
	resultType := operandType
	if comparison {
		resultType = primitive("bool")
	}
	return judgment{value: &operation{Op: node.Op, Args: []term{left.value, right.value}, Type: resultType}, typ: resultType, status: state}
}
