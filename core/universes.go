package core

import (
	"fmt"

	"sort"
)

type LevelConstant int
type LevelPlus struct {
	Base   Term
	Offset int
}
type levelMaximum struct{ Values []Term }
type levelProduct struct {
	Domains []Term
	Result  Term
}
type symbolicSort struct{ Level Term }

func (LevelConstant) coreTerm() {}
func (*LevelPlus) coreTerm()    {}
func (*levelMaximum) coreTerm() {}
func (*levelProduct) coreTerm() {}
func (*symbolicSort) coreTerm() {}

func IsLevel(t Term) bool { return t == Primitive("Level") }

func (k *Kernel) SortLevel(t Term) (Term, bool) {
	switch t := k.Reduce(t).(type) {
	case Universe:
		return LevelConstant(t), true
	case *symbolicSort:
		return t.Level, true
	}
	return nil, false
}

func (k *Kernel) SortTerm(level Term) Term {
	level = k.Reduce(level)
	if n, ok := level.(LevelConstant); ok {
		return Universe(n)
	}
	return &symbolicSort{Level: level}
}

func (k *Kernel) MaximumSort(types []Term, minimum int) Term {
	levels := []Term{LevelConstant(minimum)}
	for _, typ := range types {
		level, ok := k.SortLevel(typ)
		if !ok {
			return Unknown{}
		}
		levels = append(levels, level)
	}
	return k.SortTerm(&levelMaximum{Values: levels})
}

func (k *Kernel) ReduceLevel(t Term) Term {
	switch t := t.(type) {
	case *symbolicSort:
		return k.SortTerm(t.Level)
	case *LevelPlus:
		base := k.Reduce(t.Base)
		if n, ok := base.(LevelConstant); ok {
			return n + LevelConstant(t.Offset)
		}
		if nested, ok := base.(*LevelPlus); ok {
			return k.Reduce(&LevelPlus{Base: nested.Base, Offset: t.Offset + nested.Offset})
		}
		if t.Offset == 0 {
			return base
		}
		if maximum, ok := base.(*levelMaximum); ok {
			values := make([]Term, len(maximum.Values))
			for i, value := range maximum.Values {
				values[i] = &LevelPlus{Base: value, Offset: t.Offset}
			}
			return k.Reduce(&levelMaximum{Values: values})
		}
		return &LevelPlus{Base: base, Offset: t.Offset}
	case *levelMaximum:
		constant := 0
		atoms := map[string]*LevelPlus{}
		var collect func(Term)
		collect = func(value Term) {
			if !k.Step() {
				return
			}
			value = k.Reduce(value)
			switch value := value.(type) {
			case LevelConstant:
				constant = max(constant, int(value))
			case *levelMaximum:
				for _, item := range value.Values {
					collect(item)
				}
			default:
				part := &LevelPlus{Base: value}
				if p, ok := value.(*LevelPlus); ok {
					part = p
				}
				key := levelAtom(part.Base)
				if old := atoms[key]; old == nil || old.Offset < part.Offset {
					atoms[key] = part
				}
			}
		}
		for _, value := range t.Values {
			collect(value)
		}
		keys := []string{}
		for key := range atoms {
			keys = append(keys, key)
		}
		sort.Strings(keys)
		values := []Term{}
		minimum := 0
		for _, key := range keys {
			minimum = max(minimum, atoms[key].Offset)
			values = append(values, k.Reduce(atoms[key]))
		}
		if len(values) == 0 {
			return LevelConstant(constant)
		}
		if constant > minimum {
			values = append(values, LevelConstant(constant))
		}
		if len(values) == 1 {
			return values[0]
		}
		return &levelMaximum{Values: values}
	case *levelProduct:
		result := k.Reduce(t.Result)
		if n, ok := result.(LevelConstant); ok {
			if n == 0 {
				return n
			}
			return k.Reduce(&levelMaximum{Values: append(append([]Term{}, t.Domains...), result)})
		}
		if plus, ok := result.(*LevelPlus); ok && plus.Offset > 0 {
			return k.Reduce(&levelMaximum{Values: append(append([]Term{}, t.Domains...), result)})
		}
		return &levelProduct{Domains: k.SubstituteList(t.Domains, nil), Result: result}
	}
	return t
}

func levelAtom(t Term) string {
	switch t := t.(type) {
	case Variable:
		return fmt.Sprintf("v%d", t.ID)
	case *Meta:
		return fmt.Sprintf("m%d", t.ID)
	case *levelProduct:
		return fmt.Sprintf("p%p", t)
	}
	return fmt.Sprintf("%T:%v", t, t)
}

func (k *Kernel) EqualLevels(left, right Term) bool {
	left, right = k.Reduce(left), k.Reduce(right)
	if m, ok := left.(*Meta); ok && !m.Locked && !k.Rigid {
		return k.Solve(m, right)
	}
	if m, ok := right.(*Meta); ok && !m.Locked && !k.Rigid {
		return k.Solve(m, left)
	}
	if plus, ok := left.(*LevelPlus); ok {
		if constant, ok := right.(LevelConstant); ok && int(constant) >= plus.Offset {
			return k.EqualLevels(plus.Base, constant-LevelConstant(plus.Offset))
		}
	}
	if plus, ok := right.(*LevelPlus); ok {
		if constant, ok := left.(LevelConstant); ok && int(constant) >= plus.Offset {
			return k.EqualLevels(constant-LevelConstant(plus.Offset), plus.Base)
		}
	}
	switch left := left.(type) {
	case LevelConstant:
		other, ok := right.(LevelConstant)
		return ok && left == other
	case Variable:
		other, ok := right.(Variable)
		return ok && left.ID == other.ID
	case *Meta:
		other, ok := right.(*Meta)
		return ok && left.ID == other.ID
	case *LevelPlus:
		other, ok := right.(*LevelPlus)
		return ok && left.Offset == other.Offset && k.EqualLevels(left.Base, other.Base)
	case *levelMaximum:
		other, ok := right.(*levelMaximum)
		return ok && k.EqualList(left.Values, other.Values)
	case *levelProduct:
		other, ok := right.(*levelProduct)
		return ok && k.EqualList(left.Domains, other.Domains) && k.EqualLevels(left.Result, other.Result)
	}
	return false
}

func (k *Kernel) LevelSubstitute(t Term, replacements map[uint64]Term) Term {
	switch t := t.(type) {
	case *symbolicSort:
		return &symbolicSort{Level: k.Substitute(t.Level, replacements)}
	case *LevelPlus:
		return &LevelPlus{Base: k.Substitute(t.Base, replacements), Offset: t.Offset}
	case *levelMaximum:
		return &levelMaximum{Values: k.SubstituteList(t.Values, replacements)}
	case *levelProduct:
		return &levelProduct{Domains: k.SubstituteList(t.Domains, replacements), Result: k.Substitute(t.Result, replacements)}
	}
	return t
}

func levelChildren(t Term) []Term {
	switch t := t.(type) {
	case *symbolicSort:
		return []Term{t.Level}
	case *LevelPlus:
		return []Term{t.Base}
	case *levelMaximum:
		return t.Values
	case *levelProduct:
		return append(append([]Term{}, t.Domains...), t.Result)
	}
	return nil
}

func (k *Kernel) NonzeroLevel(t Term) bool {
	switch t := k.Reduce(t).(type) {
	case LevelConstant:
		return t > 0
	case *LevelPlus:
		return t.Offset > 0 || k.NonzeroLevel(t.Base)
	case *levelMaximum:
		for _, value := range t.Values {
			if k.NonzeroLevel(value) {
				return true
			}
		}
	}
	return false
}

func (k *Kernel) FitsSort(actual, declared Term) bool {
	if declared, ok := k.Reduce(declared).(Universe); ok && declared == 0 {
		return true
	}
	a, aOK := k.SortLevel(actual)
	b, bOK := k.SortLevel(declared)
	if !aOK || !bOK {
		return false
	}
	bound := &levelMaximum{Values: []Term{LevelConstant(1), b}}
	return k.EqualLevels(&levelMaximum{Values: []Term{a, bound}}, bound)
}
