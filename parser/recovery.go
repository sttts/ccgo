package parser

import (
	"go/token"
	"slices"
)

// ParseFileWithErrors retains parseable items after errors and returns source
// diagnostics in order. Malformed regions become Bad nodes. If delimiters are
// unclosed, the remaining region may be unrecoverable. A file with diagnostics
// is incomplete and must never be treated as a checked program or proof.
func ParseFileWithErrors(filename string, src []byte) (*File, []*Error) {
	tokens, comments, errors := lex(filename, src)
	slices.SortStableFunc(errors, compareErrorOffsets)
	p := &parser{tokens: tokens, comments: comments, recovery: true, errors: errors, source: src}
	file := p.file(filename)

	// Invalid literal tokens can parse successfully but cannot become valid terms.
	next := 0
	for i, item := range file.Items {
		span := item.Range()
		for next < len(errors) && errors[next].Position.Offset < span.Start.Offset {
			next++
		}
		if next < len(errors) && errors[next].Position.Offset < span.End.Offset {
			file.Items[i] = &Bad{Span: span}
		}
	}
	slices.SortStableFunc(p.errors, compareErrorOffsets)

	// Keep the original lexical error instead of a redundant syntax error there.
	p.errors = slices.CompactFunc(p.errors, func(a, b *Error) bool { return a.Position.Offset == b.Position.Offset })
	return file, p.errors
}

func compareErrorOffsets(a, b *Error) int { return a.Position.Offset - b.Position.Offset }

func (p *parser) file(filename string) *File {
	file := &File{Comments: p.comments}
	first, importsAllowed := true, true
	for p.current().kind != token.EOF {
		if p.take(token.SEMICOLON) {
			continue
		}
		read := func() Node {
			if first && p.current().kind == token.PACKAGE {
				start := p.advance().span.Start
				file.Package = p.ident()
				p.separator(token.EOF)
				file.PackageSpan = Span{Start: start, End: file.Package.Range().End}
				return nil
			}
			var item Node
			if p.current().kind == token.IMPORT {
				if !importsAllowed {
					p.fail("imports must precede other declarations and expressions")
				}
				item = p.importDeclaration()
			} else {
				importsAllowed = false
				if p.atOutput() {
					item = p.output()
				} else if p.atDeclaration() {
					item = p.declaration()
				} else {
					item = p.expression()
				}
			}
			p.separator(token.EOF)
			return item
		}
		var item Node
		if p.recovery {
			item = p.recoverItem(read)
		} else {
			item = read()
		}
		if item != nil {
			file.Items = append(file.Items, item)
		}
		first = false
	}
	file.Span = Span{Start: token.Position{Filename: filename, Line: 1, Column: 1}, End: p.current().span.End}
	return file
}

func (p *parser) recoverItem(read func() Node) (item Node) {
	start := p.index
	defer func() {
		if recovered := recover(); recovered != nil {
			stopped, ok := recovered.(failure)
			if !ok {
				panic(recovered)
			}
			p.errors = append(p.errors, stopped.err)

			// An unexpected token may itself begin the following declaration.
			if p.index > start && p.tokens[p.index-1].span.Start.Offset == stopped.err.Position.Offset {
				p.index--
			}
			p.synchronize(start)
			item = &Bad{Span: Span{Start: p.tokens[start].span.Start, End: p.current().span.Start}}
		}
	}()
	return read()
}

func (p *parser) synchronize(start int) {
	var delimiters []token.Token
	for i := start; i < len(p.tokens)-1; i++ {
		t := p.tokens[i]
		if i > start && i >= p.index && len(delimiters) == 0 {
			previous := p.tokens[i-1]
			boundary := previous.kind == token.SEMICOLON || previous.kind == token.RBRACE || t.span.Start.Line > previous.span.End.Line
			declaration := t.kind == token.TYPE || t.kind == token.VAR || t.kind == token.CONST || t.kind == token.IMPORT || t.kind == token.PACKAGE || t.kind == theoremToken || t.kind == lemmaToken || t.kind == corollaryToken || t.kind == tacticToken || t.kind == externToken
			if t.kind == token.IDENT && (t.text == "term" || t.text == "eval" || t.text == "extract") {
				declaration = true
			}
			if t.kind == token.FUNC && p.tokens[i+1].kind == token.IDENT {
				declaration = true
			}
			if boundary && declaration {
				p.index = i
				return
			}
		}
		switch t.kind {
		case token.LPAREN, token.LBRACK, token.LBRACE:
			delimiters = append(delimiters, t.kind)
		case token.RPAREN, token.RBRACK, token.RBRACE:
			if len(delimiters) > 0 {
				open := delimiters[len(delimiters)-1]
				matches := t.kind == token.RPAREN && open == token.LPAREN ||
					t.kind == token.RBRACK && open == token.LBRACK ||
					t.kind == token.RBRACE && open == token.LBRACE
				if matches {
					delimiters = delimiters[:len(delimiters)-1]
				}
			}
		}
	}
	p.index = len(p.tokens) - 1
}
