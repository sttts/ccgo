package interpreter

import (
	"bufio"
	"fmt"
	"io"
	"strings"

	"github.com/sttts/ccgo/parser"
)

// REPL reads Go-like declarations and expressions, collecting multiline input
// until its syntax is complete. Evaluation errors do not end the session.
func REPL(input io.Reader, output io.Writer, session *Session) error {
	if session == nil {
		session = New()
	}
	scanner := bufio.NewScanner(input)
	scanner.Buffer(make([]byte, 4096), maxSourceBytes)
	fmt.Fprintln(output, "iccgo · Shift+Enter evaluates the same terms in the web IDE. Type :help for commands.")
	var source string
	for {
		prompt := "> "
		if source != "" {
			prompt = "… "
		}
		fmt.Fprint(output, prompt)
		if !scanner.Scan() {
			if err := scanner.Err(); err != nil {
				return err
			}
			if strings.TrimSpace(source) != "" {
				_, err := parser.ParseFile("repl.ccgo", []byte(source))
				return fmt.Errorf("unfinished input: %w", err)
			}
			fmt.Fprintln(output)
			return nil
		}
		line := scanner.Text()
		if source == "" && strings.HasPrefix(strings.TrimSpace(line), ":") {
			switch strings.TrimSpace(line) {
			case ":quit", ":q":
				return nil
			case ":help", ":h":
				fmt.Fprintln(output, "Enter expressions or declarations, including multiline functions.\nterm e    show a value, preserving function bodies\neval e    show the normalized value\nextract Name = e    show proof-erased code\n:context  show bindings\n:reset    discard this session's submissions\n:quit     exit")
			case ":reset":
				session.Reset()
				fmt.Fprintln(output, "Session reset.")
			case ":context":
				for _, binding := range session.Context() {
					fmt.Fprintf(output, "%s : %s\n", binding.Name, binding.Type)
				}
			default:
				fmt.Fprintln(output, "Unknown command. Type :help.")
			}
			continue
		}
		if len(source)+len(line)+1 > maxSourceBytes {
			fmt.Fprintln(output, "Error: input exceeds the 8 MiB limit.")
			source = ""
			continue
		}
		source += line + "\n"
		if strings.TrimSpace(source) == "" {
			source = ""
			continue
		}
		if _, err := parser.ParseFile("repl.ccgo", []byte(source)); err != nil && (strings.Contains(err.Error(), "found end of input") || strings.Contains(err.Error(), "comment not terminated") || strings.Contains(err.Error(), "raw string literal not terminated")) {
			continue
		}
		values, err := session.Eval(source)
		source = ""
		if err != nil {
			fmt.Fprintln(output, "Error:", err)
			continue
		}
		for _, value := range values {
			prefix := ""
			if value.Name != "" {
				prefix = value.Name + " = "
			}
			fmt.Fprintf(output, "%s%s : %s\n", prefix, value.Value, value.Type)
		}
	}
}
