package typecheck

import (
	"fmt"
	"path"
	"slices"
	"strconv"
	"unicode"
	"unicode/utf8"

	"github.com/sttts/ccgo/parser"
)

func exported(name string) bool { r, _ := utf8.DecodeRuneInString(name); return unicode.IsUpper(r) }

func (c *checker) importDeclaration(node *parser.ImportDecl, env environment) (environment, Status) {
	state := Checked
	for _, spec := range node.Specs {
		importPath, _ := strconv.Unquote(spec.Path.Text)
		var pkg *checkedPackage
		var err error
		if importPath == "ccgo/goccgo" {
			pkg = &checkedPackage{name: "goccgo", status: Checked, exports: map[string]*symbol{"Bind": {variable: variable{ID: c.fresh(), Name: "Bind", Type: primitive("GoCCGo binding intrinsic")}, intrinsic: true, status: Checked, typeState: Checked}}, files: map[string]*Result{}}
		} else if c.loadPackage == nil {
			err = &packageLoadError{message: "No project is open. Use Open project to select the module folder containing ccgo.mod and the imported .ccgo files"}
		} else {
			pkg, err = c.loadPackage(importPath)
		}
		status, name := Invalid, path.Base(importPath)
		if err != nil {
			c.error(spec.Range(), "unresolved-import", err.Error())
			if _, ok := err.(*packageLoadError); ok {
				c.result.Diagnostics[len(c.result.Diagnostics)-1].Action = "open-project"
			}
		} else {
			status, name = pkg.status, pkg.name
			if status != Checked {
				severity, code := "information", "incomplete-import"
				message := pkg.goalMessage(fmt.Sprintf("Dependency %q", importPath))
				if len(pkg.goals) == 0 {
					code = "blocked-import"
				}
				if status == Invalid {
					severity, code = "error", "invalid-import"
					message = fmt.Sprintf("Dependency %q has errors. Open the reported source location to fix them.", importPath)
				}
				c.result.Diagnostics = append(c.result.Diagnostics, Diagnostic{Span: spec.Range(), Code: code, Message: message, Severity: severity, Related: pkg.related})
			}
		}
		state = combine(state, status)
		if spec.Name != nil {
			name = spec.Name.Name
		}
		entry := Import{Span: spec.Range(), PathSpan: spec.Path.Range(), Path: importPath, Name: name, Status: status}
		if pkg != nil {
			var files []string
			for file := range pkg.files {
				files = append(files, file)
			}
			slices.Sort(files)
			for _, file := range files {
				span := pkg.files[file].File.Range()
				if clause := pkg.files[file].File.Package; clause != nil {
					span = clause.Range()
				}
				entry.Files = append(entry.Files, span)
			}
			var members []string
			for member := range pkg.exports {
				if exported(member) {
					members = append(members, member)
				}
			}
			slices.Sort(members)
			for _, member := range members {
				binding := symbolBinding(pkg.exports[member])
				binding.Imported, binding.ImportPath, binding.Status = true, importPath, combine(binding.Status, status)
				if name != "." {
					binding.Name = name + "." + member
				}
				if name != "_" {
					entry.Bindings = append(entry.Bindings, binding)
				}
			}
		}
		c.result.Imports = append(c.result.Imports, entry)
		if name == "_" {
			continue
		}
		if name == "." {
			if pkg != nil {
				var names []string
				for name := range pkg.exports {
					names = append(names, name)
				}
				slices.Sort(names)
				for _, name := range names {
					member := pkg.exports[name]
					if exported(member.Name) {
						var imported Status
						env, imported = c.importMember(spec, member, status, env)
						state = combine(state, imported)
					}
				}
			}
			continue
		}
		span := spec.Path.Range()
		if spec.Name != nil {
			span = spec.Name.Range()
		}
		if env.current(name) {
			c.error(span, "duplicate-name", "duplicate import name "+name)
			state = Invalid
			continue
		}
		env = env.add(&symbol{variable: variable{ID: c.fresh(), Name: name, Type: primitive("package " + name)}, status: status, typeState: Checked, span: span, frame: env.frame, imported: true, importPath: importPath, pkg: pkg})
		c.info(&parser.Ident{Span: span, Name: name}, primitive("package "+name), status, env)
	}
	c.info(node, unknown{}, state, env)
	return env, state
}

func (c *checker) importMember(spec parser.ImportSpec, member *symbol, status Status, env environment) (environment, Status) {
	if env.current(member.Name) {
		c.error(spec.Range(), "duplicate-name", "duplicate imported name "+member.Name)
		return env, Invalid
	}
	copy := *member
	copy.status, copy.frame, copy.imported = combine(copy.status, status), env.frame, true
	copy.importPath, _ = strconv.Unquote(spec.Path.Text)
	return env.add(&copy), copy.status
}

func (c *checker) packageMember(node *parser.Selector, binding *symbol, env environment) judgment {
	member := binding.pkg.exports[node.Field.Name]
	c.info(node.Value, binding.Type, binding.status, env)
	if member == nil || !exported(node.Field.Name) {
		c.error(node.Field.Range(), "unexported-name", "package has no exported member "+node.Field.Name)
		return bad()
	}
	state := combine(binding.status, member.status)
	if member.tactic != nil {
		c.error(node.Range(), "tactic-as-value", "a tactic is an elaboration command, not logical evidence")
		return bad()
	}
	if member.intrinsic {
		c.error(node.Range(), "binding-intrinsic", "goccgo.Bind is only available in an extern tactic declaration")
		return bad()
	}
	value := member.value
	if state != Checked {
		state = Blocked
		if binding.status == Incomplete || member.status == Incomplete {
			state = Incomplete
		}
		open := member.variable
		open.Open = true
		value = open
	}
	c.info(node.Field, member.Type, state, env)
	c.result.Infos[len(c.result.Infos)-1].Definition = &member.span
	return judgment{value: value, typ: member.Type, status: state}
}
