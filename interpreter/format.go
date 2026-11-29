package interpreter

import (
	"go/scanner"
	"go/token"
	"strings"
)

type displayToken struct {
	kind       token.Token
	start, end int
}

// Format expands displayed normal forms without changing quoted literal text.
// It accepts CC type applications and neutral terms that go/format cannot parse.
func Format(source string) string {
	file := token.NewFileSet().AddFile("value", -1, len(source))
	var scan scanner.Scanner
	scan.Init(file, []byte(source), func(token.Position, string) {}, scanner.ScanComments)
	var tokens []displayToken
	pairs := map[int]int{}
	var stack []int
	for {
		position, kind, literal := scan.Scan()
		if kind == token.EOF {
			break
		}
		if kind == token.SEMICOLON && literal == "\n" {
			continue
		}
		if literal == "" {
			literal = kind.String()
		}
		start := file.Offset(position)
		index := len(tokens)
		tokens = append(tokens, displayToken{kind: kind, start: start, end: min(len(source), start+len(literal))})
		switch kind {
		case token.LBRACE, token.LPAREN, token.LBRACK:
			stack = append(stack, index)
		case token.RBRACE, token.RPAREN, token.RBRACK:
			if len(stack) > 0 {
				open := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				if tokens[open].kind == token.LBRACE && kind == token.RBRACE || tokens[open].kind == token.LPAREN && kind == token.RPAREN || tokens[open].kind == token.LBRACK && kind == token.RBRACK {
					pairs[open] = index
				}
			}
		}
	}
	var format func(first, last, depth int) string
	format = func(first, last, depth int) string {
		if first >= last {
			return ""
		}
		var out strings.Builder
		previous := tokens[first].start
		for i := first; i < last; i++ {
			item := tokens[i]
			out.WriteString(source[previous:item.start])
			close, grouped := pairs[i]
			if !grouped || close >= last {
				out.WriteString(source[item.start:item.end])
				previous = item.end
				continue
			}
			var separators []int
			for j := i + 1; j < close; j++ {
				if end, ok := pairs[j]; ok {
					j = end
				} else if tokens[j].kind == token.COMMA || tokens[j].kind == token.SEMICOLON {
					separators = append(separators, j)
				}
			}
			broken := close > i+1 && (item.kind == token.LBRACE || item.kind == token.LPAREN && len(separators) > 0 && tokens[close].end-item.start+depth*4 > 80)
			out.WriteString(source[item.start:item.end])
			if broken {
				body := i > 0 && (tokens[i-1].kind == token.STRUCT || source[tokens[i-1].start:tokens[i-1].end] == "sum") || tokens[i+1].kind == token.RETURN
				for _, separator := range separators {
					body = body || tokens[separator].kind == token.SEMICOLON
				}
				start := i + 1
				for _, end := range append(separators, close) {
					if start < end {
						out.WriteString("\n" + strings.Repeat("    ", depth+1))
						out.WriteString(format(start, end, depth+1))
						if !body {
							out.WriteByte(',')
						}
					}
					start = end + 1
				}
				out.WriteString("\n" + strings.Repeat("    ", depth))
			} else {
				out.WriteString(format(i+1, close, depth))
			}
			out.WriteString(source[tokens[close].start:tokens[close].end])
			previous = tokens[close].end
			i = close
		}
		return strings.TrimSpace(out.String())
	}
	return format(0, len(tokens), 0)
}
