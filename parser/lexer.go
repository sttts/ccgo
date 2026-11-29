package parser

import (
	"bytes"
	"fmt"
	"go/scanner"
	"go/token"
)

// Error identifies a lexical or syntactic error at its original source location.
type Error struct {
	Position token.Position
	Message  string
}

func (e *Error) Error() string {
	return fmt.Sprintf("%s: %s", e.Position, e.Message)
}

const (
	sumToken   token.Token = -1
	arrowToken token.Token = -2
)

type lexeme struct {
	kind token.Token
	text string
	span Span
}

func lex(filename string, src []byte) ([]lexeme, []Comment, error) {
	file := token.NewFileSet().AddFile(filename, -1, len(src))
	var firstError error
	var s scanner.Scanner
	s.Init(file, src, func(pos token.Position, message string) {
		if firstError == nil {
			firstError = &Error{Position: file.PositionFor(file.Pos(pos.Offset), false), Message: message}
		}
	}, scanner.ScanComments)
	var tokens []lexeme
	var comments []Comment
	for {
		pos, kind, text := s.Scan()
		if text == "" && kind != token.EOF {
			text = kind.String()
		}
		start := file.Offset(pos)
		end := min(start+len(text), len(src))

		// Preserve raw offsets and text where Go's scanner removes carriage returns.
		if kind == token.STRING && src[start] == '`' {
			if closing := bytes.IndexByte(src[start+1:], '`'); closing >= 0 {
				end = start + closing + 2
				text = string(src[start:end])
			}
		}
		if kind == token.COMMENT {
			if src[start+1] == '/' {
				end = len(src)
				if newline := bytes.IndexByte(src[start:], '\n'); newline >= 0 {
					end = start + newline
				}
			} else if closing := bytes.Index(src[start+2:], []byte("*/")); closing >= 0 {
				end = start + closing + 4
			}
			text = string(src[start:end])
		}
		span := Span{Start: file.PositionFor(pos, false), End: file.PositionFor(file.Pos(end), false)}
		if kind == token.COMMENT {
			comments = append(comments, Comment{Span: span, Text: text})
			continue
		}
		if kind == token.IDENT && text == "sum" {
			kind = sumToken
		}
		if kind == token.SEMICOLON && text == "\n" && len(tokens) > 0 && tokens[len(tokens)-1].kind == sumToken {
			continue
		}

		// Go's scanner supplies semicolons; join only adjacent '-' and '>'.
		if kind == token.GTR && len(tokens) > 0 {
			last := &tokens[len(tokens)-1]
			if last.kind == token.SUB && last.span.End.Offset == start {
				last.kind, last.text, last.span.End = arrowToken, "->", span.End
				continue
			}
		}
		tokens = append(tokens, lexeme{kind: kind, text: text, span: span})
		if kind == token.EOF {
			return tokens, comments, firstError
		}
	}
}
