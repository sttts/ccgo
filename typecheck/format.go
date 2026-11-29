package typecheck

import (
	"fmt"
	"strconv"
	"strings"
)

func display(t term) string {
	k := &kernel{remaining: 4000}
	return k.format(t, 0)
}

func (k *kernel) format(t term, depth int) string {
	if depth > 40 || !k.step() {
		return "…"
	}
	next := func(t term) string { return k.format(t, depth+1) }
	parameters := func(params []parameter) string {
		items := make([]string, len(params))
		for i, param := range params {
			items[i] = next(param.typ)
			if param.name != "" {
				items[i] = param.name + " " + items[i]
			}
		}
		return strings.Join(items, ", ")
	}
	value := k.reduce(t)
	if k.exhausted {
		return "…"
	}
	switch t := value.(type) {
	case universe:
		if t == 0 {
			return "Prop"
		}
		return fmt.Sprintf("Type(%d)", t-1)
	case primitive:
		return string(t)
	case variable:
		return t.name
	case literal:
		if t.typ == "string" {
			return strconv.Quote(t.text)
		}
		return t.text
	case *functionType:
		return "func(" + parameters(t.params) + ") " + next(t.result)
	case *functionValue:
		return "func(" + parameters(t.typ.params) + ") " + next(t.typ.result) + " { return " + next(t.body) + " }"
	case *multipleType:
		items := make([]string, len(t.types))
		for i, typ := range t.types {
			items[i] = next(typ)
		}
		return "(" + strings.Join(items, ", ") + ")"
	case *multipleValue:
		items := make([]string, len(t.values))
		for i, value := range t.values {
			items[i] = next(value)
		}
		return "(" + strings.Join(items, ", ") + ")"
	case *resultProjection:
		return fmt.Sprintf("%s[%d]", next(t.value), t.index)
	case *application:
		args := make([]string, len(t.args))
		for i, arg := range t.args {
			args[i] = next(arg)
		}
		return next(t.function) + "(" + strings.Join(args, ", ") + ")"
	case *operation:
		if len(t.args) == 1 {
			return t.op.String() + next(t.args[0])
		}
		return "(" + next(t.args[0]) + " " + t.op.String() + " " + next(t.args[1]) + ")"
	case *choice:
		return "switch(" + next(t.test) + ", " + next(t.yes) + ", " + next(t.no) + ")"
	case *hole, *meta, unknown:
		return "?"
	}
	return "?"
}
