package typecheck

import (
	"github.com/sttts/ccgo/core"
	"github.com/sttts/ccgo/parser"
)

func (c *checker) block(node *parser.Block, expected term, env environment) judgment {
	state := Checked
	var returned term
	var bindings []*core.Let
	startEnv := env
	previous := node.Range().Start
	for _, stmt := range node.Statements {
		c.result.Infos = append(c.result.Infos, Info{Span: parser.Span{Start: previous, End: stmt.Range().Start}, Status: state, scope: env.head, typ: expected})
		before := env
		switch stmt := stmt.(type) {
		case *parser.DeclStmt:
			var declared Status
			env, declared = c.declaration(stmt.Decl, env)
			state = combine(state, declared)
			for entry := env.head; entry != before.head && entry != nil; entry = entry.parent {
				if value := c.k.Definitions[entry.symbol.ID]; value != nil {
					bindings = append(bindings, &core.Let{Binding: entry.symbol.variable, Value: value})
				}
			}
		case *parser.ExprStmt:
			state = combine(state, c.infer(stmt.Value, env).status)
		case *parser.ReturnStmt:
			value := c.values(stmt.Values, expected, env)
			if returned == nil {
				returned = value.value
			}
			state = combine(state, value.status)
		case *parser.SwitchStmt:
			value := c.switchStatement(stmt, expected, env)
			if returned == nil {
				returned = value.value
			}
			state = combine(state, value.status)
		}
		c.info(stmt, expected, state, before)
		previous = stmt.Range().End
	}
	c.result.Infos = append(c.result.Infos, Info{Span: parser.Span{Start: previous, End: node.Range().End}, Status: state, scope: env.head, typ: expected})
	if returned == nil {
		span := node.Range()
		span.Start = span.End
		span.Start.Offset--
		span.Start.Column--
		c.error(span, "missing-return", "function body does not return a value")
		returned, state = unknown{}, Invalid
	}
	for i := len(bindings) - 1; i >= 0; i-- {
		bindings[i].Body = returned
		returned = bindings[i]
	}
	c.info(node, expected, state, startEnv)
	return judgment{value: returned, typ: expected, status: state}
}

func (c *checker) switchStatement(node *parser.SwitchStmt, expected term, env environment) judgment {
	test := c.infer(node.Value, env)
	if !c.k.Equal(test.typ, primitive("bool")) {
		return c.dataSwitch(node, test, expected, env)
	}
	state := test.status
	var branches [2]term
	var cases, defaults []parser.Case
	for _, clause := range node.Cases {
		if len(clause.Patterns) == 0 {
			defaults = append(defaults, clause)
		} else {
			cases = append(cases, clause)
		}
	}
	if len(defaults) > 1 {
		c.error(defaults[1].Range(), "duplicate-case", "switch has more than one default case")
		state = Invalid
	}

	// Go's default is a fallback even when it precedes other source cases.
	for _, clause := range append(cases, defaults...) {
		var matches []int
		if len(clause.Patterns) == 0 {
			for i := range branches {
				if branches[i] == nil {
					matches = append(matches, i)
				}
			}
		}
		for _, pattern := range clause.Patterns {
			switch pattern := pattern.(type) {
			case *parser.NamePattern:
				known := false
				if binding := env.lookup(pattern.Name); binding != nil && binding.status == Checked {
					if value, ok := c.k.Reduce(binding.value).(literal); ok && value.Type == "bool" {
						match := 0
						if value.Text == "true" {
							match = 1
						}
						matches = append(matches, match)
						known = true
					}
				}
				if !known {
					c.error(pattern.Range(), "boolean-pattern", "expected a known boolean constant or _")
					state = Invalid
				}
			case *parser.Wildcard:
				for i := range branches {
					if branches[i] == nil {
						matches = append(matches, i)
					}
				}
			default:
				c.error(pattern.Range(), "boolean-pattern", "expected a boolean pattern")
				state = Invalid
			}
		}
		inner, resultType := env, expected
		if scrutinee, ok := test.value.(variable); ok && len(matches) == 1 {
			text := "false"
			if matches[0] == 1 {
				text = "true"
			}
			value := literal{Type: "bool", Text: text}
			inner = c.refine(inner, scrutinee.ID, value)
			resultType = c.k.Substitute(expected, map[uint64]term{scrutinee.ID: value})
		}
		body := c.block(&parser.Block{Span: clause.Range(), Statements: clause.Statements}, resultType, inner)
		state = combine(state, body.status)
		for _, match := range matches {
			if branches[match] != nil {
				c.error(clause.Range(), "duplicate-case", "boolean case is already covered")
				state = Invalid
			} else {
				branches[match] = body.value
			}
		}
	}
	if branches[0] == nil || branches[1] == nil {
		c.error(node.Range(), "non-exhaustive", "boolean switch must cover both true and false")
		state = Invalid
	}
	return judgment{value: c.k.NewCase(test.value, expected, []matchArm{{Body: branches[0]}, {Body: branches[1]}}), typ: expected, status: state}
}
