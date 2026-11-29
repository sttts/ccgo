package parser

import (
	"bytes"
	"fmt"
	"go/scanner"
	"go/token"
	"strings"
	"unicode/utf8"
)

// Error identifies a lexical or syntactic error at its original source location.
type Error struct {
	Position token.Position
	End      token.Position
	Message  string
}

func (e *Error) Error() string {
	return fmt.Sprintf("%s: %s", e.Position, e.Message)
}

// Range is the source to underline. An error at EOF has an empty range.
func (e *Error) Range() Span { return Span{Start: e.Position, End: e.End} }

func sourceError(file *token.File, src []byte, offset int, message string) *Error {
	_, width := utf8.DecodeRune(src[offset:])
	return &Error{
		Position: file.PositionFor(file.Pos(offset), false),
		End:      file.PositionFor(file.Pos(offset+width), false),
		Message:  message,
	}
}

const (
	sumToken       token.Token = -1
	arrowToken     token.Token = -2
	holeToken      token.Token = -3
	theoremToken   token.Token = -4
	lemmaToken     token.Token = -5
	corollaryToken token.Token = -6
	byToken        token.Token = -7
	tacticToken    token.Token = -8
	externToken    token.Token = -9
)

type lexeme struct {
	kind token.Token
	text string
	span Span
}

func extensionToken(text string) token.Token {
	switch text {
	case "?":
		return holeToken
	case "∀", "∃":
		return token.IDENT
	default:
		return token.ILLEGAL
	}
}

func lex(filename string, src []byte) ([]lexeme, []Comment, []*Error) {
	file := token.NewFileSet().AddFile(filename, -1, len(src))
	var errors []*Error
	var s scanner.Scanner
	s.Init(file, src, func(pos token.Position, message string) {
		if pos.Offset < len(src) && strings.HasPrefix(message, "illegal character ") {
			r, _ := utf8.DecodeRune(src[pos.Offset:])
			if extensionToken(string(r)) != token.ILLEGAL {
				return
			}
		}
		errors = append(errors, sourceError(file, src, pos.Offset, message))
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
		if kind == token.ILLEGAL {
			kind = extensionToken(text)
		}

		// Extension tokens end statements like Go identifiers, including at EOF.
		if len(tokens) > 0 && extensionToken(tokens[len(tokens)-1].text) != token.ILLEGAL && kind != token.SEMICOLON {
			gapStart := tokens[len(tokens)-1].span.End.Offset
			newline := bytes.IndexByte(src[gapStart:start], '\n')
			if newline >= 0 || kind == token.EOF {
				offset := start
				if newline >= 0 {
					offset = gapStart + newline
				}
				semi := Span{Start: file.PositionFor(file.Pos(offset), false), End: file.PositionFor(file.Pos(min(offset+1, len(src))), false)}
				tokens = append(tokens, lexeme{kind: token.SEMICOLON, text: "\n", span: semi})
			}
		}
		if kind == token.IDENT {
			switch text {
			case "sum":
				kind = sumToken
			case "theorem":
				kind = theoremToken
			case "lemma":
				kind = lemmaToken
			case "corollary":
				kind = corollaryToken
			case "by":
				kind = byToken
			case "tactic":
				kind = tacticToken
			case "extern":
				kind = externToken
			}
		}
		if kind == token.SEMICOLON && text == "\n" && len(tokens) > 0 && (tokens[len(tokens)-1].kind == sumToken || tokens[len(tokens)-1].kind == byToken) {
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
			return tokens, comments, errors
		}
	}
}
