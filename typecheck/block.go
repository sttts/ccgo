package typecheck

import (
	"github.com/sttts/ccgo/parser"
)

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
		inner.frame = c.fresh()
		if scrutinee, ok := test.value.(variable); ok && len(matches) == 1 {
			text := "false"
			if matches[0] == 1 {
				text = "true"
			}
			value := literal{Type: "bool", Text: text}
			inner = c.refine(inner, scrutinee.ID, value)
			resultType = c.k.Substitute(expected, map[uint64]term{scrutinee.ID: value})
		}
		body := c.branchBlock(&parser.Block{Span: clause.Range(), Statements: clause.Statements}, resultType, inner)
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
