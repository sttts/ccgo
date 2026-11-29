package interpreter

import (
	"fmt"

	"github.com/sttts/ccgo/parser"
	"github.com/sttts/ccgo/typecheck"
)

const maxSourceBytes = 8 << 20

// Session retains accepted declarations and expressions. A failed submission
// leaves the previous environment intact.
type Session struct {
	filename string
	source   string
	initial  string
	module   *typecheck.Module
	result   *typecheck.Result
}

func New() *Session { return &Session{filename: "repl.ccgo"} }

// Open preloads a source file and optionally its local module snapshot.
func Open(filename string, source []byte, files map[string][]byte) (*Session, error) {
	if len(source) > maxSourceBytes {
		return nil, fmt.Errorf("source exceeds the 8 MiB limit")
	}
	s := &Session{filename: filename, source: string(source)}
	if files != nil {
		module, err := typecheck.NewModule(files)
		if err != nil {
			return nil, err
		}
		s.module = module
	}
	s.result = s.check(s.source)
	if err := checked(s.result); err != nil {
		return nil, err
	}
	if len(s.source) > 0 && s.source[len(s.source)-1] != '\n' {
		s.source += "\n"
	}
	s.initial = s.source
	return s, nil
}

func (s *Session) check(source string) *typecheck.Result {
	if s.module != nil {
		return s.module.Check(s.filename, []byte(source))
	}
	return typecheck.Check(s.filename, []byte(source))
}

func checked(result *typecheck.Result) error {
	for _, diagnostic := range result.Diagnostics {
		if diagnostic.Severity == "error" {
			return fmt.Errorf("%s: %s", diagnostic.Span.Start, diagnostic.Message)
		}
	}
	if result.Status != typecheck.Checked {
		return fmt.Errorf("cannot evaluate an %s submission; complete its goals and dependencies first", result.Status)
	}
	return nil
}

func (s *Session) Eval(input string) ([]typecheck.Value, error) {
	if len(s.source)+len(input)+1 > maxSourceBytes {
		return nil, fmt.Errorf("session exceeds the 8 MiB source limit; use :reset")
	}
	if _, err := parser.ParseFile(s.filename, []byte(input)); err != nil {
		return nil, err
	}
	source := s.source + input + "\n"
	result := s.check(source)
	if err := checked(result); err != nil {
		s.restore()
		return nil, err
	}
	var values []typecheck.Value
	for _, target := range Targets(result) {
		if target.Span.Start.Offset < len(s.source) {
			continue
		}
		value, err := result.Evaluate(target.Span)
		if err != nil {
			s.restore()
			return nil, err
		}
		values = append(values, value...)
	}
	s.source, s.result = source, result
	return values, nil
}

func (s *Session) restore() {
	if s.module != nil {
		_ = s.module.Update(s.filename, []byte(s.source))
	}
}

func (s *Session) Context() []typecheck.Binding {
	if s.result == nil {
		return nil
	}
	return s.result.Bindings
}

func (s *Session) Reset() {
	s.source = s.initial
	s.result = s.check(s.source)
}
