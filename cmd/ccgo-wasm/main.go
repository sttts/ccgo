//go:build js && wasm

package main

import (
	"encoding/json"
	"syscall/js"

	"github.com/sttts/ccgo/lsp"
)

func main() {
	server := lsp.NewServer()
	handle := js.FuncOf(func(this js.Value, args []js.Value) any {
		if len(args) != 1 || args[0].Type() != js.TypeString {
			return "[]"
		}
		output, err := json.Marshal(server.Handle([]byte(args[0].String())))
		if err != nil {
			return "[]"
		}
		return string(output)
	})
	js.Global().Set("ccgoHandle", handle)
	select {}
}
