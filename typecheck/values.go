package typecheck

import (
	"fmt"

	"github.com/sttts/ccgo/parser"
)

// A single expression may supply an entire result list, as in return Swap(...).
func (c *checker) values(nodes []parser.Expr, expected term, env environment) judgment {
	if len(nodes) == 1 {
		if expected != nil {
			return c.check(nodes[0], expected, env)
		}
		return c.infer(nodes[0], env)
	}
	types, values := make([]term, len(nodes)), make([]term, len(nodes))
	state := Checked
	results, multiple := c.k.reduce(expected).(*multipleType)
	for i, node := range nodes {
		var value judgment
		if multiple && i < len(results.types) {
			value = c.check(node, results.types[i], env)
		} else {
			value = c.infer(node, env)
		}
		if _, multi := c.k.reduce(value.typ).(*multipleType); multi && value.status != Invalid {
			c.error(node.Range(), "multiple-values", "a multiple-valued call must be the only expression in the list")
			value.status = Invalid
		}
		types[i], values[i], state = value.typ, value.value, combine(state, value.status)
	}
	if expected != nil && (!multiple || len(results.types) != len(nodes)) {
		want := 1
		if multiple {
			want = len(results.types)
		}
		span := parser.Span{Start: nodes[0].Range().Start, End: nodes[len(nodes)-1].Range().End}
		c.error(span, "result-arity", fmt.Sprintf("expected %d values, got %d", want, len(nodes)))
		state = Invalid
	}
	typ := c.k.multipleType(types)
	return judgment{value: &multipleValue{values: values, typ: typ}, typ: typ, status: state}
}

func (c *checker) expand(value judgment) []judgment {
	if typ, ok := c.k.reduce(value.typ).(*multipleType); ok {
		values := make([]judgment, len(typ.types))
		for i, component := range typ.types {
			values[i] = judgment{value: &resultProjection{value: value.value, index: i, typ: component}, typ: component, status: value.status}
		}
		return values
	}
	return []judgment{value}
}

func (c *checker) variableDeclaration(node *parser.VarDecl, env environment) (environment, Status) {
	var annotation term
	typeState := Checked
	if node.Type != nil {
		value := c.typeExpression(node.Type, env)
		annotation, typeState = value.value, value.status
	}
	expected := annotation
	if annotation != nil && len(node.Names) > 1 {
		types := make([]term, len(node.Names))
		for i := range types {
			types[i] = annotation
		}
		expected = c.k.multipleType(types)
	}
	value := c.values(node.Values, expected, env)
	values := c.expand(value)
	state := combine(typeState, value.status)
	if len(values) != len(node.Names) {
		c.error(node.Range(), "binding-arity", fmt.Sprintf("expected %d values for the bindings, got %d", len(node.Names), len(values)))
		state = Invalid
	}

	// No name in a malformed declaration may acquire a reducible definition.
	seen := make(map[string]bool, len(node.Names))
	for _, name := range node.Names {
		if name.Name != "_" && (seen[name.Name] || env.current(name.Name)) {
			state = Invalid
		}
		seen[name.Name] = true
	}
	for i, name := range node.Names {
		var typ, body term = unknown{}, unknown{}
		if i < len(values) {
			typ, body = values[i].typ, values[i].value
		}
		if annotation != nil {
			typ = annotation
		}
		bindingTypeState := typeState
		if annotation == nil && uncertain(typ) {
			bindingTypeState = Incomplete
		}
		var declared Status
		env, declared = c.bind(name, typ, body, state, bindingTypeState, env)
		state = combine(state, declared)
	}
	c.info(node, value.typ, state, env)
	return env, state
}
