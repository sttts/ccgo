package lsp

import (
	"bytes"
	"encoding/json"
	"fmt"
	"strings"
	"testing"
)

const testURI = "file:///program.ccgo"

func invoke(t *testing.T, s *Server, method string, params any, id any) []map[string]json.RawMessage {
	t.Helper()
	req := map[string]any{"jsonrpc": "2.0", "method": method, "params": params}
	if id != nil {
		req["id"] = id
	}
	var result []map[string]json.RawMessage
	for _, raw := range s.Handle(message(req)) {
		var decoded map[string]json.RawMessage
		if err := json.Unmarshal(raw, &decoded); err != nil {
			t.Fatal(err)
		}
		result = append(result, decoded)
	}
	return result
}

func open(t *testing.T, text string) *Server {
	t.Helper()
	s := NewServer()
	invoke(t, s, "initialize", map[string]any{}, 1)
	invoke(t, s, "textDocument/didOpen", map[string]any{"textDocument": map[string]any{"uri": testURI, "version": 1, "languageId": "ccgo", "text": text}}, nil)
	return s
}

func params(pos Position) map[string]any {
	return map[string]any{"textDocument": map[string]any{"uri": testURI}, "position": pos, "version": 1}
}

func resultOf[T any](t *testing.T, response []map[string]json.RawMessage) T {
	t.Helper()
	if len(response) != 1 || response[0]["error"] != nil {
		t.Fatalf("unexpected response: %+v", response)
	}
	var result T
	if err := json.Unmarshal(response[0]["result"], &result); err != nil {
		t.Fatal(err)
	}
	return result
}

func TestInspectAndCompleteHole(t *testing.T) {
	source := "func Identity(T Type, value T) T { return ? }\nvar later = 42\n"
	s := open(t, source)
	pos := s.documents[testURI].position(strings.Index(source, "?") + 1)
	inspection := resultOf[Inspection](t, invoke(t, s, "ccgo/inspect", params(pos), 2))
	if inspection.Version != 1 || inspection.Status != "incomplete" || !inspection.Selection.Goal || inspection.Selection.Type != "T" || len(inspection.Goals) != 1 {
		t.Fatalf("lost hole metadata: %+v", inspection)
	}
	if len(inspection.Context) != 2 || inspection.Context[1].Name != "value" {
		t.Fatalf("lost lexical context: %+v", inspection.Context)
	}
	completions := resultOf[[]Completion](t, invoke(t, s, "textDocument/completion", params(pos), 3))
	if completions[0].Label != "value" || completions[0].TextEdit.NewText != "value" || completions[0].TextEdit.Range.End.Character-completions[0].TextEdit.Range.Start.Character != 1 {
		t.Fatalf("completion does not replace the hole: %+v", completions)
	}
	for _, item := range completions {
		if item.Label == "later" || item.Label == "Identity" {
			t.Fatalf("completion contains an unavailable definition: %+v", item)
		}
	}
}

func TestDocumentVersions(t *testing.T) {
	s := open(t, "var value int = ?")
	change := func(version int, text string) []map[string]json.RawMessage {
		return invoke(t, s, "textDocument/didChange", map[string]any{"textDocument": map[string]any{"uri": testURI, "version": version}, "contentChanges": []any{map[string]any{"text": text}}}, nil)
	}
	if len(change(2, "var value int = 42")) != 1 || s.documents[testURI].result.Status != "checked" {
		t.Fatal("a new document revision was not checked")
	}
	if len(change(1, "var value = @")) != 0 || s.documents[testURI].version != 2 {
		t.Fatal("stale edits overwrote current source")
	}
	response := invoke(t, s, "ccgo/inspect", params(Position{}), 2)
	var failure rpcError
	json.Unmarshal(response[0]["error"], &failure)
	if failure.Code != -32801 {
		t.Fatalf("stale cursor query was not rejected: %+v", response)
	}
	closed := invoke(t, s, "textDocument/didClose", map[string]any{"textDocument": map[string]any{"uri": testURI}}, nil)
	if len(closed) != 1 || len(s.documents) != 0 {
		t.Fatal("closing a document did not clear its diagnostics and state")
	}
}

func TestUnicodePositions(t *testing.T) {
	text := "// 😀 λ\r\nfunc Id(α Type, value α) α { return ? }\r\n"
	doc := checkDocument(testURI, text, 1)
	for _, offset := range []int{0, strings.Index(text, "😀"), strings.Index(text, " λ"), strings.Index(text, "func"), strings.Index(text, "α"), strings.Index(text, "?"), len(text)} {
		pos := doc.position(offset)
		got, err := doc.offset(pos)
		if err != nil || got != offset {
			t.Fatalf("position round trip %d: %+v -> %d, %v", offset, pos, got, err)
		}
	}
	if _, err := doc.offset(Position{Line: 0, Character: 4}); err == nil {
		t.Fatal("a position splitting an emoji was accepted")
	}
	if _, err := doc.offset(Position{Line: -1}); err == nil {
		t.Fatal("a negative line was accepted")
	}
	if offset, err := doc.offset(Position{Line: 0, Character: 1000}); err != nil || offset != strings.Index(text, "\r\n") {
		t.Fatal("characters beyond the line should clamp before CRLF")
	}
}

func TestDefinitionHoverAndSymbols(t *testing.T) {
	text := "var original = 42\nfunc F(value int) int { return value + original }\n"
	s := open(t, text)
	doc := s.documents[testURI]
	for _, name := range []string{"value", "original"} {
		pos := doc.position(strings.LastIndex(text, name))
		locations := resultOf[[]Location](t, invoke(t, s, "textDocument/definition", params(pos), 2))
		if len(locations) != 1 || locations[0].URI != testURI || locations[0].Range.Start != doc.position(strings.Index(text, name)) {
			t.Fatalf("incorrect definition for %s: %+v", name, locations)
		}
		if resultOf[json.RawMessage](t, invoke(t, s, "textDocument/hover", params(pos), 3)) == nil {
			t.Fatal("no hover for a typed identifier")
		}
	}
	symbols := resultOf[[]map[string]any](t, invoke(t, s, "textDocument/documentSymbol", params(Position{}), 4))
	if len(symbols) != 2 || symbols[1]["name"] != "F" {
		t.Fatalf("incorrect outline: %+v", symbols)
	}
	comment := open(t, "var original = 42\n// original\nvar text = \"original\"\n")
	commentDoc := comment.documents[testURI]
	for _, offset := range []int{strings.Index(commentDoc.text, "// original") + 3, strings.LastIndex(commentDoc.text, "original")} {
		if len(commentDoc.definition(offset)) != 0 || len(commentDoc.completions(offset)) != 0 {
			t.Fatal("a comment or string was treated as an identifier")
		}
	}
}

func TestProtocolAndFraming(t *testing.T) {
	s := NewServer()
	if response := invoke(t, s, "ccgo/inspect", params(Position{}), 1); response[0]["error"] == nil {
		t.Fatal("an uninitialized request succeeded")
	}
	for _, invalid := range []string{"{", "null", "[]", `{"jsonrpc":"1.0","id":1,"method":"initialize"}`} {
		if response := s.Handle([]byte(invalid)); len(response) != 1 || !bytes.Contains(response[0], []byte(`"error"`)) {
			t.Fatalf("invalid request was accepted: %s", invalid)
		}
	}
	var input bytes.Buffer
	for _, req := range []string{
		`{"jsonrpc":"2.0","id":"start","method":"initialize","params":{}}`,
		`{"jsonrpc":"2.0","id":2,"method":"shutdown"}`,
		`{"jsonrpc":"2.0","method":"exit"}`,
	} {
		fmt.Fprintf(&input, "Content-Length: %d\r\n\r\n%s", len(req), req)
	}
	var output bytes.Buffer
	if err := Serve(&input, &output); err != nil || !strings.Contains(output.String(), `"id":"start"`) || !strings.Contains(output.String(), `"result":null`) {
		t.Fatalf("invalid stdio session: %v, %s", err, &output)
	}
	for _, input := range []string{"Content-Length: -1\r\n\r\n", "Content-Length: 3\r\n\r\n{}", "\r\n{}", "Content-Length: 999999999\r\n\r\n"} {
		if err := Serve(strings.NewReader(input), &bytes.Buffer{}); err == nil {
			t.Fatalf("invalid frame was accepted: %q", input)
		}
	}
}

func TestMultipleResultFeatures(t *testing.T) {
	source := "func Swap(A, B Type, a A, b B) (B, A) { return b, a }\nvar text, number = Swap(42, \"hello\")\ntext\nnumber\n"
	s := open(t, source)
	doc := s.documents[testURI]
	if diagnostics := doc.diagnostics(); len(diagnostics) != 0 {
		t.Fatalf("multiple results produced diagnostics: %+v", diagnostics)
	}
	for name, want := range map[string]string{"text": "string", "number": "int"} {
		offset := strings.LastIndex(source, name)
		inspection := doc.inspect(offset)
		if inspection.Selection == nil || inspection.Selection.Type != want {
			t.Fatalf("incorrect type for %s: %+v", name, inspection.Selection)
		}
		locations := doc.definition(offset)
		if len(locations) != 1 || locations[0].Range.Start != doc.position(strings.Index(source, name)) {
			t.Fatalf("incorrect definition for %s: %+v", name, locations)
		}
	}
	symbols := doc.symbols()
	if len(symbols) != 3 {
		t.Fatalf("not all result bindings appear in the outline: %+v", symbols)
	}
}

func FuzzHandle(f *testing.F) {
	for _, input := range []string{`{}`, `{`, `{"jsonrpc":"2.0","id":1,"method":"initialize"}`, `{"jsonrpc":"2.0","method":"textDocument/didChange","params":{}}`} {
		f.Add([]byte(input))
	}
	f.Fuzz(func(t *testing.T, input []byte) {
		s := NewServer()
		s.Handle([]byte(`{"jsonrpc":"2.0","id":1,"method":"initialize"}`))
		for _, output := range s.Handle(input) {
			if !json.Valid(output) {
				t.Fatal("server returned invalid JSON")
			}
		}
	})
}
