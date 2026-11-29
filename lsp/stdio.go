package lsp

import (
	"bufio"
	"fmt"
	"io"
	"strconv"
	"strings"
)

// Serve runs an LSP session using Content-Length framed UTF-8 JSON messages.
func Serve(input io.Reader, output io.Writer) error {
	s := NewServer()
	reader := bufio.NewReader(input)
	for !s.exited {
		length := -1
		for {
			line, err := reader.ReadString('\n')
			if err != nil {
				if err == io.EOF && line == "" && length == -1 {
					return nil
				}
				return err
			}
			if strings.TrimSpace(line) == "" {
				break
			}
			key, value, ok := strings.Cut(line, ":")
			if ok && strings.EqualFold(key, "Content-Length") {
				parsed, err := strconv.Atoi(strings.TrimSpace(value))
				if err != nil || parsed < 0 || parsed > 16<<20 || length != -1 {
					return fmt.Errorf("invalid Content-Length header")
				}
				length = parsed
			}
		}
		if length < 0 {
			return fmt.Errorf("missing Content-Length header")
		}
		body := make([]byte, length)
		if _, err := io.ReadFull(reader, body); err != nil {
			return err
		}
		for _, response := range s.Handle(body) {
			if _, err := fmt.Fprintf(output, "Content-Length: %d\r\n\r\n", len(response)); err != nil {
				return err
			}
			if _, err := output.Write(response); err != nil {
				return err
			}
		}
	}
	return s.exitError()
}
