package parser

import "go/token"

// Whitespace distinguishes output commands from ordinary function calls.
func (p *parser) atOutput() bool {
	start := p.current()
	if start.kind != token.IDENT || start.text != "term" && start.text != "eval" && start.text != "extract" {
		return false
	}
	next := p.tokens[p.index+1]
	if start.span.End.Offset == next.span.Start.Offset {
		return false
	}
	if start.text == "extract" {
		return next.kind == token.IDENT
	}
	return startsType(next.kind) || next.kind == token.INT || next.kind == token.STRING || next.kind == token.CHAR ||
		next.kind == token.ADD || next.kind == token.SUB || next.kind == token.NOT || next.kind == token.XOR
}

func (p *parser) output() *OutputStmt {
	start := p.advance()
	var name string
	if start.text == "extract" {
		name = p.expect(token.IDENT).text
		p.expect(token.ASSIGN)
	}
	value := p.expression()
	return &OutputStmt{Span: Span{Start: start.span.Start, End: value.Range().End}, Command: start.text, Name: name, Value: value}
}

func (p *parser) controlExpression() Expr {
	return p.binary(token.LowestPrec+1, expressionContext{function: true})
}

func (p *parser) valueBlock() Expr {
	p.expect(token.LBRACE)
	for p.take(token.SEMICOLON) {
	}
	value := p.expression()
	for p.take(token.SEMICOLON) {
	}
	p.expect(token.RBRACE)
	return value
}

func (p *parser) caseHeader() ([]Pattern, Span) {
	begin := p.advance()
	var patterns []Pattern
	switch begin.kind {
	case token.CASE:
		for {
			patterns = append(patterns, p.pattern(p.elementValue()))
			if !p.take(token.COMMA) {
				break
			}
		}
	case token.DEFAULT:
	default:
		p.failAt(begin, "expected a case or default")
	}
	end := p.expect(token.COLON)
	return patterns, Span{Start: begin.span.Start, End: end.span.End}
}

func (p *parser) switchExpression(start lexeme) *SwitchExpr {
	defer p.enter()()
	value := p.controlExpression()
	p.expect(token.LBRACE)
	result := &SwitchExpr{Value: value}
	for p.current().kind != token.RBRACE {
		if p.take(token.SEMICOLON) {
			continue
		}
		patterns, span := p.caseHeader()
		branch := p.expression()
		span.End = branch.Range().End
		result.Cases = append(result.Cases, ExprCase{Span: span, Patterns: patterns, Value: branch})
		if !p.take(token.SEMICOLON) && p.current().kind != token.RBRACE {
			p.fail("expected a semicolon or newline after the branch expression")
		}
	}
	end := p.expect(token.RBRACE)
	result.Span = Span{Start: start.span.Start, End: end.span.End}
	return result
}

func (p *parser) ifStatement() *IfStmt {
	defer p.enter()()
	start := p.expect(token.IF)
	result := &IfStmt{Condition: p.controlExpression(), Then: p.block()}
	end := result.Then.Range().End
	if p.take(token.ELSE) {
		if p.current().kind == token.IF {
			result.Else = p.ifStatement()
		} else {
			result.Else = p.block()
		}
		end = result.Else.Range().End
	}
	result.Span = Span{Start: start.span.Start, End: end}
	return result
}

func (p *parser) simpleStatement(control bool) Stmt {
	read := p.expression
	if control {
		read = p.controlExpression
	}
	left := []Expr{read()}
	for p.take(token.COMMA) {
		left = append(left, read())
	}
	op := p.current()
	switch op.kind {
	case token.ASSIGN, token.DEFINE, token.ADD_ASSIGN, token.SUB_ASSIGN, token.MUL_ASSIGN, token.QUO_ASSIGN, token.REM_ASSIGN,
		token.AND_ASSIGN, token.OR_ASSIGN, token.XOR_ASSIGN, token.SHL_ASSIGN, token.SHR_ASSIGN, token.AND_NOT_ASSIGN:
		p.advance()
		right := p.expressionList()
		return &AssignStmt{Span: Span{Start: left[0].Range().Start, End: right[len(right)-1].Range().End}, Left: left, Right: right, Op: op.kind}
	case token.INC, token.DEC:
		p.advance()
		return &AssignStmt{Span: Span{Start: left[0].Range().Start, End: op.span.End}, Left: left, Op: op.kind}
	}
	if len(left) != 1 {
		p.fail("a statement requires an assignment or one expression")
	}
	return &ExprStmt{Span: left[0].Range(), Value: left[0]}
}

func (p *parser) forStatement() *ForStmt {
	defer p.enter()()
	start := p.expect(token.FOR)
	result := &ForStmt{}
	if p.current().kind != token.LBRACE {
		var first Stmt
		if p.current().kind != token.SEMICOLON {
			first = p.simpleStatement(true)
		}
		if p.take(token.SEMICOLON) {
			result.Init = first
			if p.current().kind != token.SEMICOLON {
				result.Condition = p.controlExpression()
			}
			p.expect(token.SEMICOLON)
			if p.current().kind != token.LBRACE {
				result.Post = p.simpleStatement(true)
			}
		} else if expression, ok := first.(*ExprStmt); ok {
			result.Condition = expression.Value
		} else {
			p.fail("a for initializer requires the condition and post semicolons")
		}
	}
	result.Body = p.block()
	result.Span = Span{Start: start.span.Start, End: result.Body.Range().End}
	return result
}
