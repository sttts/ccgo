package typecheck

import "github.com/sttts/ccgo/parser"

func expressionCase(pattern parser.Pattern, value parser.Expr) parser.Case {
	return parser.Case{Span: value.Range(), Patterns: []parser.Pattern{pattern}, Statements: []parser.Stmt{
		&parser.ReturnStmt{Span: value.Range(), Values: []parser.Expr{value}},
	}}
}

func (c *checker) functionalCase(condition parser.Expr, cases []parser.Case, expected term, env environment, span parser.Span) judgment {
	var inferred *meta
	if expected == nil {
		inferred = &meta{ID: c.fresh(), Type: unknown{}, Allowed: env.allowed()}
		expected = inferred
	}
	value := c.switchStatement(&parser.SwitchStmt{Span: span, Value: condition, Cases: cases}, expected, env)
	if inferred != nil && inferred.Solution == nil && value.status == Checked {
		c.error(span, "cannot-infer", "cannot infer this case expression's result type; add an annotation")
		value.status = Invalid
	}
	return value
}

func (c *checker) ifExpression(node *parser.IfExpr, expected term, env environment) judgment {
	return c.functionalCase(node.Condition, []parser.Case{
		expressionCase(&parser.NamePattern{Span: node.Then.Range(), Name: "true"}, node.Then),
		expressionCase(&parser.NamePattern{Span: node.Else.Range(), Name: "false"}, node.Else),
	}, expected, env, node.Range())
}

func (c *checker) switchExpression(node *parser.SwitchExpr, expected term, env environment) judgment {
	cases := make([]parser.Case, len(node.Cases))
	for i, branch := range node.Cases {
		cases[i] = parser.Case{Span: branch.Range(), Patterns: branch.Patterns, Statements: []parser.Stmt{
			&parser.ReturnStmt{Span: branch.Value.Range(), Values: []parser.Expr{branch.Value}},
		}}
	}
	return c.functionalCase(node.Value, cases, expected, env, node.Range())
}
