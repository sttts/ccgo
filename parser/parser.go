package parser

import (
	"fmt"
	"go/token"
)

// ParseFile parses declarations, expressions and term/eval output commands.
// It accepts ? holes, but does not infer their types or check logical soundness.
func ParseFile(filename string, src []byte) (*File, error) {
	return parse(filename, src, func(p *parser) *File {
		return p.file(filename)
	})
}

// ParseExpr parses exactly one expression, optionally followed by semicolons.
func ParseExpr(filename string, src []byte) (Expr, error) {
	return parse(filename, src, func(p *parser) Expr {
		expr := p.expression()
		for p.take(token.SEMICOLON) {
		}
		p.expect(token.EOF)
		return expr
	})
}

type parser struct {
	tokens   []lexeme
	comments []Comment
	index    int
	depth    int
	recovery bool
	errors   []*Error
	source   []byte
}

type failure struct{ err *Error }

func parse[T Node](filename string, src []byte, build func(*parser) T) (result T, err error) {
	tokens, comments, diagnostics := lex(filename, src)
	if len(diagnostics) != 0 {
		return result, diagnostics[0]
	}
	p := &parser{tokens: tokens, comments: comments, source: src}
	defer func() {
		if recovered := recover(); recovered != nil {
			if stopped, ok := recovered.(failure); ok {
				var zero T
				result, err = zero, stopped.err
			} else {
				panic(recovered)
			}
		}
	}()
	return build(p), nil
}

func (p *parser) current() lexeme { return p.tokens[p.index] }

func (p *parser) advance() lexeme {
	t := p.current()
	if t.kind != token.EOF {
		p.index++
	}
	return t
}

func (p *parser) take(kind token.Token) bool {
	if p.current().kind != kind {
		return false
	}
	p.advance()
	return true
}

func (p *parser) expect(kind token.Token) lexeme {
	if p.current().kind != kind {
		p.fail("expected %q", kind.String())
	}
	return p.advance()
}

func (p *parser) fail(format string, args ...any) {
	p.failAt(p.current(), format, args...)
}

func (p *parser) failAt(t lexeme, format string, args ...any) {
	found := fmt.Sprintf("%q", t.text)
	if t.kind == token.EOF {
		found = "end of input"
	}
	panic(failure{&Error{Position: t.span.Start, End: t.span.End, Message: fmt.Sprintf(format, args...) + ", found " + found}})
}

func (p *parser) enter() func() {
	if p.depth >= 256 {
		p.fail("maximum syntax nesting exceeded")
	}
	p.depth++
	return func() { p.depth-- }
}

func (p *parser) separator(end token.Token) {
	if !p.take(token.SEMICOLON) && p.current().kind != end {
		p.fail("expected a semicolon or newline")
	}
}

func (p *parser) ident() *Ident {
	t := p.expect(token.IDENT)
	return &Ident{Span: t.span, Name: t.text}
}

func (p *parser) atDeclaration() bool {
	switch p.current().kind {
	case token.TYPE, token.VAR, token.CONST, theoremToken, lemmaToken, corollaryToken, tacticToken, externToken:
		return true
	case token.FUNC:
		return p.tokens[p.index+1].kind == token.IDENT
	}
	return false
}

func (p *parser) declaration() Decl {
	start := p.advance()
	switch start.kind {
	case tacticToken, externToken:
		return p.tacticDeclaration(start)
	case token.TYPE:
		decl := &TypeDecl{Name: p.ident()}
		if p.current().kind == token.LPAREN {
			decl.Params, decl.Indices = p.parameters(true, true)
		}
		decl.Alias = p.take(token.ASSIGN)
		decl.Type = p.typeExpression()
		if decl.Alias && (p.current().kind == token.STRUCT || p.current().kind == sumToken) {
			decl.Universe = decl.Type
			decl.Type = p.typeExpression()
		}
		decl.Span = Span{Start: start.span.Start, End: decl.Type.Range().End}
		return decl
	case token.VAR, token.CONST:
		decl := &VarDecl{Names: []*Ident{p.ident()}, Constant: start.kind == token.CONST}
		for p.take(token.COMMA) {
			decl.Names = append(decl.Names, p.ident())
		}
		if p.current().kind != token.ASSIGN {
			decl.Type = p.typeExpression()
		}
		p.expect(token.ASSIGN)
		decl.Values = p.expressionList()
		decl.Span = Span{Start: start.span.Start, End: decl.Values[len(decl.Values)-1].Range().End}
		return decl
	case token.FUNC, theoremToken, lemmaToken, corollaryToken:
		var name Expr = p.ident()
		for p.take(token.PERIOD) {
			field := p.ident()
			name = &Selector{Span: Span{Start: name.Range().Start, End: field.Range().End}, Value: name, Field: field}
		}
		signature := p.signature(start.span.Start)
		decl := &FuncDecl{Span: signature.Span, Name: name, Signature: signature}
		if start.kind != token.FUNC {
			decl.Proof = start.text
		}
		if p.take(byToken) {
			decl.Tactic = p.tacticBlock()
			decl.Span.End = decl.Tactic.Range().End
			return decl
		}
		if p.current().kind == token.LBRACE {
			decl.Body = p.block()
			decl.Span.End = decl.Body.Range().End
		}
		return decl
	}
	p.fail("expected a declaration")
	return nil
}

// expressionContext prevents a result type or switch value consuming its body.
type expressionContext struct {
	composite bool
	function  bool
	results   bool
}

func (p *parser) expression() Expr {
	return p.binary(token.LowestPrec+1, expressionContext{composite: true, function: true})
}

func (p *parser) typeExpression() Expr {
	return p.binary(token.LowestPrec+1, expressionContext{})
}

func (p *parser) expressionList() []Expr {
	values := []Expr{p.expression()}
	for p.take(token.COMMA) {
		values = append(values, p.expression())
	}
	return values
}

func (p *parser) binary(minimum int, context expressionContext) Expr {
	defer p.enter()()
	left := p.operand(context)
	for {
		op := p.current()
		precedence := op.kind.Precedence()
		if precedence < minimum {
			return left
		}
		p.advance()
		right := p.binary(precedence+1, context)
		left = &BinaryExpr{Span: Span{Start: left.Range().Start, End: right.Range().End}, Op: op.kind, Left: left, Right: right}
	}
}

func (p *parser) operand(context expressionContext) Expr {
	t := p.advance()
	var value Expr
	switch t.kind {
	case byToken:
		body := p.tacticBlock()
		value = &ByExpr{Span: Span{Start: t.span.Start, End: body.Range().End}, Body: body}
	case token.IDENT:
		value = &Ident{Span: t.span, Name: t.text}
	case holeToken:
		value = &Hole{Span: t.span}
	case token.INT, token.FLOAT, token.IMAG, token.CHAR, token.STRING:
		value = &Literal{Span: t.span, Kind: t.kind, Text: t.text}
	case token.LPAREN:
		inner := p.expression()
		if context.results && p.take(token.COMMA) {
			types := []Expr{inner}
			for p.current().kind != token.RPAREN {
				types = append(types, p.typeExpression())
				if !p.take(token.COMMA) {
					break
				}
			}
			end := p.expect(token.RPAREN)
			return &ResultList{Span: Span{Start: t.span.Start, End: end.span.End}, Types: types}
		}
		end := p.expect(token.RPAREN)
		value = &ParenExpr{Span: Span{Start: t.span.Start, End: end.span.End}, Value: inner}
	case token.ADD, token.SUB, token.NOT, token.XOR, token.ELLIPSIS:
		inner := p.binary(token.HighestPrec+1, context)
		span := Span{Start: t.span.Start, End: inner.Range().End}
		if t.kind == token.ELLIPSIS {
			return &Spread{Span: span, Value: inner}
		}
		return &UnaryExpr{Span: span, Op: t.kind, Value: inner}
	case token.LBRACK:
		length := p.expression()
		p.expect(token.RBRACK)
		element := p.typeExpression()
		value = &ArrayType{Span: Span{Start: t.span.Start, End: element.Range().End}, Length: length, Element: element}
	case token.FUNC:
		signature := p.signature(t.span.Start)
		value = signature
		if context.function && p.current().kind == token.LBRACE {
			body := p.block()
			value = &FuncLiteral{Span: Span{Start: t.span.Start, End: body.Range().End}, Signature: signature, Body: body}
		}
	case token.IF:
		condition := p.controlExpression()
		then := p.valueBlock()
		p.expect(token.ELSE)
		var otherwise Expr
		if p.current().kind == token.IF {
			otherwise = p.expression()
		} else {
			otherwise = p.valueBlock()
		}
		value = &IfExpr{Span: Span{Start: t.span.Start, End: p.tokens[p.index-1].span.End}, Condition: condition, Then: then, Else: otherwise}
	case token.SWITCH:
		value = p.switchExpression(t)
	case token.STRUCT, sumToken:
		fields, end := p.fields(t.kind == sumToken)
		span := Span{Start: t.span.Start, End: end}
		if t.kind == sumToken {
			value = &SumType{Span: span, Alternatives: fields}
		} else {
			value = &StructType{Span: span, Fields: fields}
		}
	default:
		p.failAt(t, "expected an expression")
	}
	return p.postfix(value, context)
}

func (p *parser) postfix(value Expr, context expressionContext) Expr {
	for {
		switch p.current().kind {
		case token.LPAREN:
			p.advance()
			var args []Expr
			for p.current().kind != token.RPAREN {
				args = append(args, p.expression())
				if !p.take(token.COMMA) {
					break
				}
			}
			end := p.expect(token.RPAREN)
			value = &Call{Span: Span{Start: value.Range().Start, End: end.span.End}, Function: value, Args: args}
		case token.PERIOD:
			p.advance()
			field := p.ident()
			value = &Selector{Span: Span{Start: value.Range().Start, End: field.Range().End}, Value: value, Field: field}
		case token.LBRACK:
			p.advance()
			index := p.expression()
			end := p.expect(token.RBRACK)
			value = &Index{Span: Span{Start: value.Range().Start, End: end.span.End}, Value: value, Index: index}
		case token.LBRACE:
			if !context.composite || !compositeType(value) {
				return value
			}
			value = p.composite(value)
		default:
			return value
		}
	}
}

func compositeType(value Expr) bool {
	switch value.(type) {
	case *Ident, *Selector, *Call, *ArrayType, *StructType, *SumType:
		return true
	}
	return false
}

func (p *parser) composite(typ Expr) *CompositeLiteral {
	defer p.enter()()
	start := p.expect(token.LBRACE).span.Start
	if typ != nil {
		start = typ.Range().Start
	}
	literal := &CompositeLiteral{Type: typ}
	for p.current().kind != token.RBRACE {
		value := p.elementValue()
		element := Element{Span: value.Range(), Value: value}
		if p.take(token.COLON) {
			element.Key, element.Value = value, p.elementValue()
			element.Span.End = element.Value.Range().End
		}
		literal.Elements = append(literal.Elements, element)
		if !p.take(token.COMMA) {
			break
		}
	}
	end := p.expect(token.RBRACE)
	literal.Span = Span{Start: start, End: end.span.End}
	return literal
}

func (p *parser) elementValue() Expr {
	if p.current().kind == token.LBRACE {
		return p.composite(nil)
	}
	return p.expression()
}

func (p *parser) signature(start token.Position) *FuncType {
	params, _ := p.parameters(false, false)
	result := p.binary(token.LowestPrec+1, expressionContext{results: true})
	return &FuncType{Span: Span{Start: start, End: result.Range().End}, Params: params, Result: result}
}

func (p *parser) parameters(indicesAllowed, namesRequired bool) ([]Parameter, []Parameter) {
	p.expect(token.LPAREN)
	params := p.parameterSection(namesRequired)
	var indices []Parameter
	if p.current().kind == token.SEMICOLON && p.current().text == ";" && indicesAllowed {
		p.advance()
		indices = p.parameterSection(true)
	}
	p.expect(token.RPAREN)
	return params, indices
}

func (p *parser) parameterSection(namesRequired bool) []Parameter {
	var params []Parameter
	pending := 0
	named := namesRequired
	for p.current().kind != token.RPAREN && p.current().kind != token.SEMICOLON {
		first := p.typeExpression()
		name := parameterName(first)
		param := Parameter{Span: first.Range(), Type: first}
		if name != nil && startsType(p.current().kind) {
			if p.current().kind == token.IDENT && p.current().text == "rec" {
				param.Recursive = true
				span := p.advance().span
				param.RecSpan = &span
			}
			param.Name, param.Type = name, p.typeExpression()
			param.Span.End = param.Type.Range().End

			// A grouped name list such as x, y T shares its following type.
			for i := pending; i < len(params); i++ {
				previousName := parameterName(params[i].Type)
				if previousName == nil {
					p.fail("cannot mix named and unnamed parameters")
				}
				params[i].Name, params[i].Type = previousName, param.Type
				params[i].Recursive, params[i].RecSpan = param.Recursive, param.RecSpan
				params[i].Span.End = param.Type.Range().End
			}
			named = true
			pending = len(params) + 1
		}
		params = append(params, param)
		if !p.take(token.COMMA) {
			break
		}
	}
	if named && pending < len(params) {
		p.fail("expected a type for named parameters")
	}
	return params
}

func parameterName(expr Expr) *Ident {
	switch expr := expr.(type) {
	case *Ident:
		return expr
	}
	return nil
}

func startsType(kind token.Token) bool {
	switch kind {
	case token.IDENT, holeToken, token.FUNC, token.STRUCT, sumToken, token.LBRACK, token.LPAREN, token.IF, token.SWITCH:
		return true
	}
	return false
}

func (p *parser) fields(sum bool) ([]Field, token.Position) {
	p.expect(token.LBRACE)
	var fields []Field
	for p.current().kind != token.RBRACE {
		if p.take(token.SEMICOLON) {
			continue
		}
		field := Field{Names: []*Ident{p.ident()}}
		for p.take(token.COMMA) {
			field.Names = append(field.Names, p.ident())
		}
		field.Type = p.typeExpression()
		end := field.Type.Range().End
		if sum && p.take(arrowToken) {
			field.Result = p.typeExpression()
			end = field.Result.Range().End
		}
		field.Span = Span{Start: field.Names[0].Range().Start, End: end}
		fields = append(fields, field)
		p.separator(token.RBRACE)
	}
	return fields, p.expect(token.RBRACE).span.End
}

func (p *parser) block() *Block {
	defer p.enter()()
	start := p.expect(token.LBRACE)
	block := &Block{}
	for p.current().kind != token.RBRACE {
		if p.take(token.SEMICOLON) {
			continue
		}
		block.Statements = append(block.Statements, p.statement())
		p.separator(token.RBRACE)
	}
	end := p.expect(token.RBRACE)
	block.Span = Span{Start: start.span.Start, End: end.span.End}
	return block
}

func (p *parser) statement() Stmt {
	if p.atOutput() {
		return p.output()
	}
	if p.atDeclaration() {
		decl := p.declaration()
		return &DeclStmt{Span: decl.Range(), Decl: decl}
	}
	switch p.current().kind {
	case token.RETURN:
		start := p.advance()
		values := p.expressionList()
		return &ReturnStmt{Span: Span{Start: start.span.Start, End: values[len(values)-1].Range().End}, Values: values}
	case token.SWITCH:
		return p.switchStatement()
	case token.IF:
		return p.ifStatement()
	case token.FOR:
		return p.forStatement()
	case token.BREAK, token.CONTINUE:
		branch := p.advance()
		return &BranchStmt{Span: branch.span, Kind: branch.kind}
	case token.LBRACE:
		return p.block()
	}
	return p.simpleStatement(false)
}

func (p *parser) switchStatement() *SwitchStmt {
	defer p.enter()()
	start := p.expect(token.SWITCH)
	value := p.typeExpression()
	p.expect(token.LBRACE)
	switchStmt := &SwitchStmt{Value: value}
	for p.current().kind != token.RBRACE {
		if p.take(token.SEMICOLON) {
			continue
		}
		patterns, header := p.caseHeader()
		clause := Case{Patterns: patterns}
		end := header.End
		for p.current().kind != token.CASE && p.current().kind != token.DEFAULT && p.current().kind != token.RBRACE {
			if p.take(token.SEMICOLON) {
				continue
			}
			stmt := p.statement()
			clause.Statements = append(clause.Statements, stmt)
			end = stmt.Range().End
			if !p.take(token.SEMICOLON) && p.current().kind != token.RBRACE {
				p.fail("expected a semicolon or newline")
			}
		}
		clause.Span = Span{Start: header.Start, End: end}
		switchStmt.Cases = append(switchStmt.Cases, clause)
	}
	end := p.expect(token.RBRACE)
	switchStmt.Span = Span{Start: start.span.Start, End: end.span.End}
	return switchStmt
}

func (p *parser) importDeclaration() *ImportDecl {
	start := p.expect(token.IMPORT)
	decl := &ImportDecl{}
	if p.take(token.LPAREN) {
		for p.current().kind != token.RPAREN {
			if p.take(token.SEMICOLON) {
				continue
			}
			decl.Specs = append(decl.Specs, p.importSpec())
			p.separator(token.RPAREN)
		}
		end := p.expect(token.RPAREN)
		decl.Span = Span{Start: start.span.Start, End: end.span.End}
	} else {
		spec := p.importSpec()
		decl.Specs = append(decl.Specs, spec)
		decl.Span = Span{Start: start.span.Start, End: spec.Range().End}
	}
	return decl
}

func (p *parser) importSpec() ImportSpec {
	start := p.current().span.Start
	spec := ImportSpec{}
	if p.current().kind == token.IDENT {
		spec.Name = p.ident()
	} else if p.current().kind == token.PERIOD {
		t := p.advance()
		spec.Name = &Ident{Span: t.span, Name: t.text}
	}
	path := p.expect(token.STRING)
	spec.Path = &Literal{Span: path.span, Kind: token.STRING, Text: path.text}
	spec.Span = Span{Start: start, End: path.span.End}
	return spec
}

func (p *parser) pattern(expr Expr) Pattern {
	switch expr := expr.(type) {
	case *Ident:
		if expr.Name == "_" {
			return &Wildcard{Span: expr.Span}
		}
		return &NamePattern{Span: expr.Span, Name: expr.Name}
	case *Literal:
		return &LiteralPattern{Span: expr.Span, Value: expr}
	case *UnaryExpr:
		if _, ok := expr.Value.(*Literal); ok && (expr.Op == token.ADD || expr.Op == token.SUB) {
			return &LiteralPattern{Span: expr.Span, Value: expr}
		}
	case *CompositeLiteral:
		pattern := &ConstructorPattern{Span: expr.Span, Type: expr.Type}
		for _, element := range expr.Elements {
			pattern.Elements = append(pattern.Elements, PatternElement{Span: element.Span, Key: element.Key, Value: p.pattern(element.Value)})
		}
		return pattern
	}
	panic(failure{&Error{Position: expr.Range().Start, End: expr.Range().End, Message: "expected a constructor, name, literal, or wildcard pattern"}})
}
