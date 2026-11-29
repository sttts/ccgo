package typecheck

import "github.com/sttts/ccgo/parser"

func (c *checker) block(node *parser.Block, expected term, env environment) judgment {
	state := Checked
	var returned term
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
	c.info(node, expected, state, startEnv)
	return judgment{value: returned, typ: expected, status: state}
}

func (c *checker) switchStatement(node *parser.SwitchStmt, expected term, env environment) judgment {
	test := c.infer(node.Value, env)
	if !c.k.equal(test.typ, primitive("bool")) {
		if test.status == Checked {
			c.error(node.Value.Range(), "unsupported-pattern-match", "only exhaustive boolean switches are implemented in the CC-core checker")
			return bad()
		}
		return judgment{value: unknown{}, typ: expected, status: test.status}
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
					if value, ok := c.k.reduce(binding.value).(literal); ok && value.typ == "bool" {
						match := 0
						if value.text == "true" {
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
			value := literal{typ: "bool", text: text}
			inner = c.refine(inner, scrutinee.id, value)
			resultType = c.k.substitute(expected, map[uint64]term{scrutinee.id: value})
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
	return judgment{value: &choice{test: test.value, yes: branches[1], no: branches[0], typ: expected}, typ: expected, status: state}
}
