package parser

import (
	"bytes"
	"go/token"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"
)

// ParseModule reads the single module directive in ccgo.mod.
// Dependency declarations and other directives are not supported.
func ParseModule(filename string, src []byte) (*Module, error) {
	file := token.NewFileSet().AddFile(filename, -1, len(src))
	file.SetLinesForContent(src)
	errorAt := func(offset int, message string) error {
		return &Error{Position: file.Position(file.Pos(offset)), Message: message}
	}
	end := bytes.IndexByte(src, '\n')
	if end < 0 {
		end = len(src)
	}
	line := string(src[:end])
	fields := strings.Fields(line)
	if len(fields) != 2 || fields[0] != "module" {
		return nil, errorAt(0, "expected a single line: module <path>")
	}
	raw := fields[1]
	directiveEnd := strings.Index(line, "module") + len("module")
	start := directiveEnd + strings.Index(line[directiveEnd:], raw)
	path := raw
	if strings.HasPrefix(path, `"`) {
		unquoted, err := strconv.Unquote(path)
		if err != nil {
			return nil, errorAt(start, "invalid quoted module path")
		}
		path = unquoted
	}
	if !validModulePath(path) {
		return nil, errorAt(start, "invalid module path")
	}
	if remaining := src[end:]; len(bytes.TrimSpace(remaining)) != 0 {
		offset := len(src) - len(bytes.TrimLeftFunc(remaining, unicode.IsSpace))
		return nil, errorAt(offset, "ccgo.mod supports only the module directive")
	}
	return &Module{Span: Span{Start: file.Position(file.Pos(0)), End: file.Position(file.Pos(start + len(raw)))}, Path: path}, nil
}

func validModulePath(path string) bool {
	if path == "" || !utf8.ValidString(path) || strings.ContainsAny(path, "\\\"'`:@") || strings.ContainsFunc(path, unicode.IsSpace) {
		return false
	}
	for _, part := range strings.Split(path, "/") {
		if part == "" || part == "." || part == ".." {
			return false
		}
	}
	return !strings.ContainsFunc(path, unicode.IsControl)
}
