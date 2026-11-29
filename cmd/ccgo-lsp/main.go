package main

import (
	"fmt"
	"os"

	"github.com/sttts/ccgo/lsp"
)

func main() {
	if err := lsp.Serve(os.Stdin, os.Stdout); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}
