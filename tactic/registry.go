package tactic

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"runtime"
	"slices"
	"strings"
)

const APIVersion = "1"

type Implementation struct {
	ImportPath, Export, Version, ID string
	Parameters                      []Category
	Targets                         []string
	Handler                         Handler
}

// Registry is frozen at construction. Its fingerprint identifies the linked inventory.
type Registry struct {
	entries     map[string]Implementation
	fingerprint string
}

func NewRegistry(implementations ...Implementation) (*Registry, error) {
	r := &Registry{entries: map[string]Implementation{}}
	var inventory []string
	for _, impl := range implementations {
		key := impl.ImportPath + ":" + impl.Export
		if impl.ImportPath == "" || impl.Export == "" || impl.ID == "" || impl.Version != APIVersion || impl.Handler == nil || len(impl.Targets) == 0 {
			return nil, fmt.Errorf("invalid tactic implementation %q", key)
		}
		if _, exists := r.entries[key]; exists {
			return nil, fmt.Errorf("duplicate tactic implementation %q", key)
		}
		for _, category := range impl.Parameters {
			if !ValidCategory(category) {
				return nil, fmt.Errorf("unknown tactic category %q", category)
			}
		}
		for _, target := range impl.Targets {
			if target != "native" && target != "wasm" {
				return nil, fmt.Errorf("unknown tactic target %q", target)
			}
		}
		impl.Parameters, impl.Targets = slices.Clone(impl.Parameters), slices.Clone(impl.Targets)
		slices.Sort(impl.Targets)
		r.entries[key] = impl
		inventory = append(inventory, fmt.Sprintf("%s|%s|%s|%v|%v", key, impl.Version, impl.ID, impl.Parameters, impl.Targets))
	}
	slices.Sort(inventory)
	hash := sha256.Sum256([]byte(strings.Join(inventory, "\n")))
	r.fingerprint = hex.EncodeToString(hash[:])
	return r, nil
}
func ValidCategory(c Category) bool {
	switch c {
	case BinderCategory, Term, TypeExpr, Tactics, String, Bool, Nat:
		return true
	}
	s := string(c)
	return len(s) < 256 && strings.HasPrefix(s, "List(") && strings.HasSuffix(s, ")") && ValidCategory(Category(s[5:len(s)-1]))
}
func (r *Registry) Lookup(importPath, export string) (Implementation, bool) {
	if r == nil {
		return Implementation{}, false
	}
	impl, ok := r.entries[importPath+":"+export]
	impl.Parameters, impl.Targets = slices.Clone(impl.Parameters), slices.Clone(impl.Targets)
	return impl, ok
}
func (r *Registry) Fingerprint() string {
	if r == nil {
		return "no-host-tactics"
	}
	return r.fingerprint
}
func (r *Registry) Inventory() []Implementation {
	if r == nil {
		return nil
	}
	var keys []string
	for key := range r.entries {
		keys = append(keys, key)
	}
	slices.Sort(keys)
	var result []Implementation
	for _, key := range keys {
		impl := r.entries[key]
		impl.Parameters, impl.Targets = slices.Clone(impl.Parameters), slices.Clone(impl.Targets)
		result = append(result, impl)
	}
	return result
}
func CurrentTarget() string {
	if runtime.GOARCH == "wasm" {
		return "wasm"
	}
	return "native"
}
