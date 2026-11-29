package typecheck

import (
	"fmt"
	"go/token"
	"math/big"
	"reflect"
	"sort"

	"github.com/sttts/ccgo/parser"
)

type levelConstant int
type levelPlus struct {
	base   term
	offset int
}
type levelMaximum struct{ values []term }
type levelProduct struct {
	domains []term
	result  term
}
type symbolicSort struct{ level term }

func (levelConstant) coreTerm() {}
func (*levelPlus) coreTerm()    {}
func (*levelMaximum) coreTerm() {}
func (*levelProduct) coreTerm() {}
func (*symbolicSort) coreTerm() {}

func isLevel(t term) bool { return t == primitive("Level") }

func (k *kernel) sortLevel(t term) (term, bool) {
	switch t := k.reduce(t).(type) {
	case universe:
		return levelConstant(t), true
	case *symbolicSort:
		return t.level, true
	}
	return nil, false
}

func (k *kernel) sortTerm(level term) term {
	level = k.reduce(level)
	if n, ok := level.(levelConstant); ok {
		return universe(n)
	}
	return &symbolicSort{level: level}
}

func (k *kernel) maximumSort(types []term, minimum int) term {
	levels := []term{levelConstant(minimum)}
	for _, typ := range types {
		level, ok := k.sortLevel(typ)
		if !ok {
			return unknown{}
		}
		levels = append(levels, level)
	}
	return k.sortTerm(&levelMaximum{values: levels})
}

func (k *kernel) reduceLevel(t term) term {
	switch t := t.(type) {
	case *symbolicSort:
		return k.sortTerm(t.level)
	case *levelPlus:
		base := k.reduce(t.base)
		if n, ok := base.(levelConstant); ok {
			return n + levelConstant(t.offset)
		}
		if nested, ok := base.(*levelPlus); ok {
			return k.reduce(&levelPlus{base: nested.base, offset: t.offset + nested.offset})
		}
		if t.offset == 0 {
			return base
		}
		if maximum, ok := base.(*levelMaximum); ok {
			values := make([]term, len(maximum.values))
			for i, value := range maximum.values {
				values[i] = &levelPlus{base: value, offset: t.offset}
			}
			return k.reduce(&levelMaximum{values: values})
		}
		return &levelPlus{base: base, offset: t.offset}
	case *levelMaximum:
		constant := 0
		atoms := map[string]*levelPlus{}
		var collect func(term)
		collect = func(value term) {
			if !k.step() {
				return
			}
			value = k.reduce(value)
			switch value := value.(type) {
			case levelConstant:
				constant = max(constant, int(value))
			case *levelMaximum:
				for _, item := range value.values {
					collect(item)
				}
			default:
				part := &levelPlus{base: value}
				if p, ok := value.(*levelPlus); ok {
					part = p
				}
				key := levelAtom(part.base)
				if old := atoms[key]; old == nil || old.offset < part.offset {
					atoms[key] = part
				}
			}
		}
		for _, value := range t.values {
			collect(value)
		}
		keys := []string{}
		for key := range atoms {
			keys = append(keys, key)
		}
		sort.Strings(keys)
		values := []term{}
		minimum := 0
		for _, key := range keys {
			minimum = max(minimum, atoms[key].offset)
			values = append(values, k.reduce(atoms[key]))
		}
		if len(values) == 0 {
			return levelConstant(constant)
		}
		if constant > minimum {
			values = append(values, levelConstant(constant))
		}
		if len(values) == 1 {
			return values[0]
		}
		return &levelMaximum{values: values}
	case *levelProduct:
		result := k.reduce(t.result)
		if n, ok := result.(levelConstant); ok {
			if n == 0 {
				return n
			}
			return k.reduce(&levelMaximum{values: append(append([]term{}, t.domains...), result)})
		}
		if plus, ok := result.(*levelPlus); ok && plus.offset > 0 {
			return k.reduce(&levelMaximum{values: append(append([]term{}, t.domains...), result)})
		}
		return &levelProduct{domains: k.substituteList(t.domains, nil), result: result}
	}
	return t
}

func levelAtom(t term) string {
	switch t := t.(type) {
	case variable:
		return fmt.Sprintf("v%d", t.id)
	case *meta:
		return fmt.Sprintf("m%d", t.id)
	case *levelProduct:
		return fmt.Sprintf("p%p", t)
	}
	return fmt.Sprintf("%T:%v", t, t)
}

func (k *kernel) equalLevels(left, right term) bool {
	left, right = k.reduce(left), k.reduce(right)
	if m, ok := left.(*meta); ok && !m.locked && !k.rigid {
		return k.solve(m, right)
	}
	if m, ok := right.(*meta); ok && !m.locked && !k.rigid {
		return k.solve(m, left)
	}
	if plus, ok := left.(*levelPlus); ok {
		if constant, ok := right.(levelConstant); ok && int(constant) >= plus.offset {
			return k.equalLevels(plus.base, constant-levelConstant(plus.offset))
		}
	}
	if plus, ok := right.(*levelPlus); ok {
		if constant, ok := left.(levelConstant); ok && int(constant) >= plus.offset {
			return k.equalLevels(constant-levelConstant(plus.offset), plus.base)
		}
	}
	switch left := left.(type) {
	case levelConstant:
		other, ok := right.(levelConstant)
		return ok && left == other
	case variable:
		other, ok := right.(variable)
		return ok && left.id == other.id
	case *meta:
		other, ok := right.(*meta)
		return ok && left.id == other.id
	case *levelPlus:
		other, ok := right.(*levelPlus)
		return ok && left.offset == other.offset && k.equalLevels(left.base, other.base)
	case *levelMaximum:
		other, ok := right.(*levelMaximum)
		return ok && k.equalList(left.values, other.values)
	case *levelProduct:
		other, ok := right.(*levelProduct)
		return ok && k.equalList(left.domains, other.domains) && k.equalLevels(left.result, other.result)
	}
	return false
}

func (k *kernel) levelSubstitute(t term, replacements map[uint64]term) term {
	switch t := t.(type) {
	case *symbolicSort:
		return &symbolicSort{level: k.substitute(t.level, replacements)}
	case *levelPlus:
		return &levelPlus{base: k.substitute(t.base, replacements), offset: t.offset}
	case *levelMaximum:
		return &levelMaximum{values: k.substituteList(t.values, replacements)}
	case *levelProduct:
		return &levelProduct{domains: k.substituteList(t.domains, replacements), result: k.substitute(t.result, replacements)}
	}
	return t
}

func levelChildren(t term) []term {
	switch t := t.(type) {
	case *symbolicSort:
		return []term{t.level}
	case *levelPlus:
		return []term{t.base}
	case *levelMaximum:
		return t.values
	case *levelProduct:
		return append(append([]term{}, t.domains...), t.result)
	}
	return nil
}

func (k *kernel) nonzeroLevel(t term) bool {
	switch t := k.reduce(t).(type) {
	case levelConstant:
		return t > 0
	case *levelPlus:
		return t.offset > 0 || k.nonzeroLevel(t.base)
	case *levelMaximum:
		for _, value := range t.values {
			if k.nonzeroLevel(value) {
				return true
			}
		}
	}
	return false
}

func (k *kernel) fitsSort(actual, declared term) bool {
	if declared, ok := k.reduce(declared).(universe); ok && declared == 0 {
		return true
	}
	a, aOK := k.sortLevel(actual)
	b, bOK := k.sortLevel(declared)
	if !aOK || !bOK {
		return false
	}
	bound := &levelMaximum{values: []term{levelConstant(1), b}}
	return k.equalLevels(&levelMaximum{values: []term{a, bound}}, bound)
}

func (c *checker) levelExpression(expr parser.Expr, env environment) judgment {
	if ident, ok := expr.(*parser.Ident); ok {
		binding := env.lookup(ident.Name)
		if binding != nil && isLevel(binding.typ) {
			c.info(ident, binding.typ, binding.status, env)
			return judgment{value: binding.value, typ: binding.typ, status: binding.status}
		}
	}
	if expression, ok := expr.(*parser.BinaryExpr); ok && expression.Op == token.ADD {
		left, right := c.levelExpression(expression.Left, env), c.levelExpression(expression.Right, env)
		if n, ok := c.k.reduce(right.value).(levelConstant); ok {
			return judgment{value: &levelPlus{base: left.value, offset: int(n)}, typ: primitive("Level"), status: combine(left.status, right.status)}
		}
		if n, ok := c.k.reduce(left.value).(levelConstant); ok {
			return judgment{value: &levelPlus{base: right.value, offset: int(n)}, typ: primitive("Level"), status: combine(left.status, right.status)}
		}
		c.error(expr.Range(), "universe-level", "a universe offset must be a nonnegative constant")
		return bad()
	}
	value := c.check(expr, primitive("int"), env)
	if value.status != Checked {
		return value
	}
	if integer, ok := c.k.reduce(value.value).(literal); ok && integer.typ == "int" {
		n, valid := new(big.Int).SetString(integer.text, 10)
		if valid && n.IsInt64() && n.Sign() >= 0 && n.Int64() <= 1000000 {
			return judgment{value: levelConstant(n.Int64()), typ: primitive("Level"), status: Checked}
		}
	}
	c.error(expr.Range(), "universe-level", "universe levels must be nonnegative constants or universe parameters")
	return bad()
}

// Free names in Type(u) and Sort(u) introduce implicit, nonnegative universe parameters.
func (c *checker) universeParameters(node parser.Node, parameters []parser.Parameter, env environment) ([]parameter, environment) {
	bound := map[string]bool{}
	for _, param := range parameters {
		if param.Name != nil {
			bound[param.Name.Name] = true
		}
	}
	var levels []parameter
	var walk func(reflect.Value)
	var levelNames func(parser.Expr)
	levelNames = func(expr parser.Expr) {
		switch expr := expr.(type) {
		case *parser.Ident:
			if bound[expr.Name] || env.lookup(expr.Name) != nil {
				return
			}
			param := parameter{id: c.fresh(), name: expr.Name, typ: primitive("Level")}
			levels = append(levels, param)
			env = env.add(&symbol{variable: param, value: param, status: Checked, typeState: Checked, frame: c.fresh(), span: expr.Range()})
		case *parser.BinaryExpr:
			levelNames(expr.Left)
			levelNames(expr.Right)
		case *parser.ParenExpr:
			levelNames(expr.Value)
		}
	}
	walk = func(value reflect.Value) {
		if !value.IsValid() {
			return
		}
		if value.Kind() == reflect.Interface || value.Kind() == reflect.Pointer {
			if value.IsNil() {
				return
			}
			if call, ok := value.Interface().(*parser.Call); ok {
				if name, ok := call.Function.(*parser.Ident); ok && (name.Name == "Type" || name.Name == "Sort") && len(call.Args) == 1 {
					levelNames(call.Args[0])
				}
			}
			walk(value.Elem())
			return
		}
		switch value.Kind() {
		case reflect.Struct:
			for i := 0; i < value.NumField(); i++ {
				walk(value.Field(i))
			}
		case reflect.Slice:
			for i := 0; i < value.Len(); i++ {
				walk(value.Index(i))
			}
		}
	}
	walk(reflect.ValueOf(node))
	return levels, env
}
