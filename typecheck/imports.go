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
		if c.loadPackage == nil {
			err = fmt.Errorf("open a local project with ccgo.mod to resolve imports")
		} else {
			pkg, err = c.loadPackage(importPath)
		}
		status, name := Invalid, path.Base(importPath)
		if err != nil {
			c.error(spec.Range(), "unresolved-import", err.Error())
		} else {
			status, name = pkg.status, pkg.name
			if status != Checked {
				severity, code := "information", "incomplete-import"
				if status == Invalid {
					severity, code = "error", "invalid-import"
				}
				c.result.Diagnostics = append(c.result.Diagnostics, Diagnostic{Span: spec.Range(), Code: code, Message: fmt.Sprintf("import %q is not fully checked (%s), including its dependencies", importPath, status), Severity: severity, Related: pkg.related})
			}
		}
		state = combine(state, status)
		if spec.Name != nil {
			name = spec.Name.Name
		}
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
					if exported(member.name) {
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
		env = env.add(&symbol{variable: variable{id: c.fresh(), name: name, typ: primitive("package " + name)}, status: status, typeState: Checked, span: span, frame: env.frame, imported: true, pkg: pkg})
		c.info(&parser.Ident{Span: span, Name: name}, primitive("package "+name), status, env)
	}
	c.info(node, unknown{}, state, env)
	return env, state
}

func (c *checker) importMember(spec parser.ImportSpec, member *symbol, status Status, env environment) (environment, Status) {
	if env.current(member.name) {
		c.error(spec.Range(), "duplicate-name", "duplicate imported name "+member.name)
		return env, Invalid
	}
	copy := *member
	copy.status, copy.frame, copy.imported = combine(copy.status, status), env.frame, true
	return env.add(&copy), copy.status
}

func (c *checker) packageMember(node *parser.Selector, binding *symbol, env environment) judgment {
	member := binding.pkg.exports[node.Field.Name]
	c.info(node.Value, binding.typ, binding.status, env)
	if member == nil || !exported(node.Field.Name) {
		c.error(node.Field.Range(), "unexported-name", "package has no exported member "+node.Field.Name)
		return bad()
	}
	state := combine(binding.status, member.status)
	value := member.value
	if state != Checked {
		state = Blocked
		if binding.status == Incomplete || member.status == Incomplete {
			state = Incomplete
		}
		open := member.variable
		open.open = true
		value = open
	}
	c.info(node.Field, member.typ, state, env)
	c.result.Infos[len(c.result.Infos)-1].Definition = &member.span
	return judgment{value: value, typ: member.typ, status: state}
}
