package parser

import "go/token"

func (p *parser) tacticDeclaration(start lexeme) Decl {
	if start.kind == externToken {
		p.expect(tacticToken)
	}
	decl := &TacticDecl{Name: p.ident()}
	decl.Params, _ = p.parameters(false, true)
	if start.kind == externToken {
		p.expect(token.ASSIGN)
		binding := p.expression()
		var ok bool
		decl.Binding, ok = binding.(*Call)
		if !ok {
			p.fail("expected a GoCCGo binding call")
		}
		decl.Span = Span{Start: start.span.Start, End: binding.Range().End}
	} else {
		decl.Body = p.tacticBlock()
		decl.Span = Span{Start: start.span.Start, End: decl.Body.Range().End}
	}
	return decl
}

func (p *parser) tacticBlock() *TacticBlock {
	defer p.enter()()
	start := p.expect(token.LBRACE)
	body := &TacticBlock{}
	for p.current().kind != token.RBRACE && p.current().kind != token.EOF {
		if p.take(token.SEMICOLON) {
			continue
		}
		body.Commands = append(body.Commands, p.tacticCommand())
	}
	end := p.expect(token.RBRACE)
	body.Span = Span{Start: start.span.Start, End: end.span.End}
	return body
}

func (p *parser) tacticCommand() (command *TacticCommand) {
	start := p.index
	defer func() {
		if recovered := recover(); recovered != nil {
			stopped, ok := recovered.(failure)
			if !ok || !p.recovery {
				panic(recovered)
			}
			p.errors = append(p.errors, stopped.err)
			depth := 0
			for i := start; i < len(p.tokens); i++ {
				t := p.tokens[i]
				if depth == 0 && i > start {
					if t.kind == token.RBRACE || t.kind == token.EOF {
						p.index = i
						break
					}
					if t.kind == token.SEMICOLON {
						p.index = i + 1
						break
					}
					if t.span.Start.Line > p.tokens[i-1].span.End.Line && t.kind == token.IDENT && p.tokens[i+1].kind == token.LPAREN {
						p.index = i
						break
					}
				}
				if t.kind == token.LBRACE {
					depth++
				}
				if t.kind == token.RBRACE {
					depth--
				}
				if t.kind == token.EOF {
					p.index = i
					break
				}
			}
			span := Span{Start: p.tokens[start].span.Start, End: p.current().span.Start}
			command = &TacticCommand{Span: span, Invalid: true}
		}
	}()
	command = &TacticCommand{}
	if p.current().kind == holeToken {
		t := p.advance()
		command.Name = &Hole{Span: t.span}
		command.Span = t.span
	} else {
		name := Expr(p.ident())
		for p.take(token.PERIOD) {
			field := p.ident()
			name = &Selector{Span: Span{Start: name.Range().Start, End: field.Range().End}, Value: name, Field: field}
		}
		command.Name = name
		open := p.expect(token.LPAREN)
		argumentStart := open.span.End.Offset
		for p.current().kind != token.RPAREN {
			expr := p.expression()
			span := expr.Range()
			command.Args = append(command.Args, Syntax{Span: span, Text: string(p.source[argumentStart:p.current().span.Start.Offset]), Expr: expr})
			if !p.take(token.COMMA) {
				break
			}
			argumentStart = p.tokens[p.index-1].span.End.Offset
		}
		end := p.expect(token.RPAREN)
		command.Span = Span{Start: name.Range().Start, End: end.span.End}
	}
	p.separator(token.RBRACE)
	return command
}
