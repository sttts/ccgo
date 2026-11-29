package typecheck

import (
	"fmt"
	"io/fs"
	"path"
	"slices"
	"strings"

	"github.com/sttts/ccgo/parser"
)

// Module checks local .ccgo packages from a ccgo.mod and an in-memory snapshot.
// Imports never fetch remote code. A check uses one coherent dependency graph.
type Module struct {
	Path  string
	files map[string][]byte
}

func NewModule(files map[string][]byte) (*Module, error) {
	manifest, ok := files["ccgo.mod"]
	if !ok {
		return nil, fmt.Errorf("project requires a ccgo.mod at its root")
	}
	mod, err := parser.ParseModule("ccgo.mod", manifest)
	if err != nil {
		return nil, err
	}
	m := &Module{Path: mod.Path, files: make(map[string][]byte, len(files))}
	size := 0
	for name, source := range files {
		if !fs.ValidPath(name) || strings.Contains(name, "\\") {
			return nil, fmt.Errorf("invalid project path %q", name)
		}
		if name != "ccgo.mod" && !strings.HasSuffix(name, ".ccgo") {
			continue
		}
		if len(source) > 8<<20 {
			return nil, fmt.Errorf("%s exceeds the 8 MiB file limit", name)
		}
		size += len(source)
		if size > 32<<20 {
			return nil, fmt.Errorf("project exceeds the 32 MiB limit")
		}
		m.files[name] = slices.Clone(source)
	}
	return m, nil
}

func (m *Module) Filenames() []string {
	var names []string
	for name := range m.files {
		if strings.HasSuffix(name, ".ccgo") {
			names = append(names, name)
		}
	}
	slices.Sort(names)
	return names
}

func (m *Module) Source(name string) ([]byte, bool) {
	source, ok := m.files[name]
	return slices.Clone(source), ok
}

// Update replaces a source overlay; the next Check rebuilds its dependency graph.
func (m *Module) Update(name string, source []byte) error {
	if !fs.ValidPath(name) || strings.Contains(name, "\\") || !strings.HasSuffix(name, ".ccgo") {
		return fmt.Errorf("invalid ccgo source path %q", name)
	}
	if len(source) > 8<<20 {
		return fmt.Errorf("document exceeds the 8 MiB limit")
	}
	size := len(source)
	for file, data := range m.files {
		if file != name {
			size += len(data)
		}
	}
	if size > 32<<20 {
		return fmt.Errorf("project exceeds the 32 MiB limit")
	}
	m.files[name] = slices.Clone(source)
	return nil
}

type checkedPackage struct {
	name    string
	status  Status
	exports map[string]*symbol
	files   map[string]*Result
	related []RelatedDiagnostic
}

type moduleCheck struct {
	module *Module
	cache  map[string]*checkedPackage
	active map[string]bool
}

func (m *Module) Check(filename string, source []byte) *Result {
	if err := m.Update(filename, source); err != nil {
		result := Check(filename, source)
		result.Status = Invalid
		result.Diagnostics = append(result.Diagnostics, Diagnostic{Span: result.File.Range(), Code: "invalid-source-path", Message: err.Error(), Severity: "error"})
		return result
	}
	session := &moduleCheck{module: m, cache: map[string]*checkedPackage{}, active: map[string]bool{}}
	dir := path.Dir(filename)
	importPath := m.Path
	if dir != "." {
		importPath += "/" + dir
	}
	pkg, err := session.load(importPath)
	if err != nil {
		panic(err)
	}
	result := pkg.files[filename]
	if result.Status != pkg.status {
		span := result.File.Range()
		if result.File.Package != nil {
			span = result.File.Package.Range()
		}
		severity, code := "information", "incomplete-package"
		if pkg.status == Invalid {
			severity, code = "error", "invalid-package"
		}
		result.Diagnostics = append(result.Diagnostics, Diagnostic{Span: span, Code: code, Message: "another file in this package is not fully checked", Severity: severity, Related: pkg.related})
		result.Status = pkg.status
	}
	return result
}

func (s *moduleCheck) load(importPath string) (*checkedPackage, error) {
	if s.active[importPath] {
		return nil, fmt.Errorf("import cycle through %q", importPath)
	}
	if pkg := s.cache[importPath]; pkg != nil {
		return pkg, nil
	}
	if len(s.active) >= 128 {
		return nil, fmt.Errorf("maximum import depth exceeded")
	}
	if importPath != s.module.Path && !strings.HasPrefix(importPath, s.module.Path+"/") {
		return nil, fmt.Errorf("package %q is outside module %q; external dependencies are not configured", importPath, s.module.Path)
	}
	dir := strings.TrimPrefix(importPath, s.module.Path)
	dir = strings.TrimPrefix(dir, "/")
	if dir == "" {
		dir = "."
	}
	if !fs.ValidPath(dir) {
		return nil, fmt.Errorf("invalid import path %q", importPath)
	}
	var names []string
	for _, name := range s.module.Filenames() {
		if path.Dir(name) == dir {
			names = append(names, name)
		}
	}
	if len(names) == 0 {
		return nil, fmt.Errorf("package %q has no .ccgo source files", importPath)
	}
	s.active[importPath] = true
	defer delete(s.active, importPath)
	pkg := &checkedPackage{status: Checked, exports: map[string]*symbol{}, files: map[string]*Result{}}
	globals := (&checker{}).prelude()
	for _, name := range names {
		result, final := checkSource(name, s.module.files[name], globals, s.load)
		if result.File.Package == nil || pkg.name != "" && result.File.Package.Name != pkg.name {
			span := result.File.Range()
			if result.File.Package != nil {
				span = result.File.Package.Range()
			}
			result.Diagnostics = append(result.Diagnostics, Diagnostic{Span: span, Code: "package-name", Message: "module files must declare the same package name in each directory", Severity: "error"})
			result.Status = Invalid
		} else {
			pkg.name = result.File.Package.Name
		}
		pkg.files[name] = result
		pkg.status = combine(pkg.status, result.Status)
		var added []*symbol
		for entry := final.head; entry != globals.head; entry = entry.parent {
			if !entry.symbol.imported {
				added = append(added, entry.symbol)
			}
		}
		for i := len(added) - 1; i >= 0; i-- {
			globals = globals.add(added[i])
		}
		for _, goal := range result.Goals {
			if len(pkg.related) < 8 {
				pkg.related = append(pkg.related, RelatedDiagnostic{Span: goal.Span, Message: "Open goal. Expected: " + goal.Expected})
			}
		}
		for _, diagnostic := range result.Diagnostics {
			if len(pkg.related) >= 8 {
				break
			}
			if len(diagnostic.Related) > 0 {
				pkg.related = append(pkg.related, diagnostic.Related[:min(len(diagnostic.Related), 8-len(pkg.related))]...)
			} else {
				pkg.related = append(pkg.related, RelatedDiagnostic{Span: diagnostic.Span, Message: diagnostic.Message})
			}
		}
	}
	for entry := globals.head; entry != nil; entry = entry.parent {
		if !entry.symbol.prelude {
			pkg.exports[entry.symbol.name] = entry.symbol
		}
	}
	s.cache[importPath] = pkg
	return pkg, nil
}
