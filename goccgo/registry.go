// Package goccgo contains the Go tactics statically linked into native and WASM
// builds. ccgo source binds them through the virtual package ccgo/goccgo.
package goccgo

import "github.com/sttts/ccgo/tactic"

var registry = mustRegistry()

func mustRegistry() *tactic.Registry {
	r, err := tactic.NewRegistry(tactic.Implementation{
		ImportPath: "github.com/sttts/ccgo/goccgo", Export: "Identity",
		Version: tactic.APIVersion, ID: "ccgo-identity-v1", Targets: []string{"native", "wasm"},
		Handler: Identity,
	})
	if err != nil {
		panic(err)
	}
	return r
}
func Registry() *tactic.Registry { return registry }

func Identity(ctx *tactic.Context, _ tactic.Arguments) error {
	p := ctx.FreshBinder("p")
	if err := ctx.Intro(p); err != nil {
		return err
	}
	return ctx.Exact(tactic.Ref(p))
}
