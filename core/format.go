package core

import (
	"fmt"
	"strconv"
	"strings"
)

func Display(t Term) string {
	k := &Kernel{Remaining: 4000}
	return k.Format(t, 0)
}

func (k *Kernel) Format(t Term, depth int) string {
	if depth > 40 || !k.Step() {
		return "…"
	}
	next := func(t Term) string { return k.Format(t, depth+1) }
	parameters := func(params []Parameter) string {
		items := make([]string, len(params))
		for i, param := range params {
			items[i] = next(param.Type)
			if param.Name != "" {
				items[i] = param.Name + " " + items[i]
			}
		}
		return strings.Join(items, ", ")
	}
	value := t
	if !k.formatTerm {
		value = k.Reduce(t)
	}
	if k.Exhausted {
		return "…"
	}
	switch t := value.(type) {
	case *Meta:
		if t.Solution != nil {
			return next(t.Solution)
		}
		return "?"
	case *GoalReference:
		if t.Goal.Value != nil {
			return next(k.Substitute(t.Goal.Value, t.Arguments))
		}
		return "?"
	case *Reference:
		return t.Name
	case *Let:
		return "func() " + next(k.TypeOf(t)) + " { const " + t.Binding.Name + " " + next(t.Binding.Type) + " = " + next(t.Value) + "; return " + next(t.Body) + " }()"
	case LevelConstant:
		return fmt.Sprint(int(t))
	case *LevelPlus:
		return fmt.Sprintf("%s+%d", next(t.Base), t.Offset)
	case *levelMaximum:
		parts := []string{}
		for _, v := range t.Values {
			parts = append(parts, next(v))
		}
		return "max(" + strings.Join(parts, ", ") + ")"
	case *levelProduct:
		return "product(" + next(t.Result) + ")"
	case *symbolicSort:
		if plus, ok := k.Reduce(t.Level).(*LevelPlus); ok && plus.Offset > 0 {
			return "Type(" + next(&LevelPlus{Base: plus.Base, Offset: plus.Offset - 1}) + ")"
		}
		return "Sort(" + next(t.Level) + ")"
	case Universe:
		if t == 0 {
			return "Prop"
		}
		return fmt.Sprintf("Type(%d)", t-1)
	case Primitive:
		return string(t)
	case Variable:
		return t.Name
	case Literal:
		if t.Type == "string" {
			return strconv.Quote(t.Text)
		}
		return t.Text
	case *FunctionType:
		return "func(" + parameters(t.Params) + ") " + next(t.Result)
	case *FunctionValue:
		return "func(" + parameters(t.Type.Params) + ") " + next(t.Type.Result) + " { return " + next(t.Body) + " }"
	case *MultipleType:
		items := make([]string, len(t.Types))
		for i, typ := range t.Types {
			items[i] = next(typ)
		}
		return "(" + strings.Join(items, ", ") + ")"
	case *MultipleValue:
		items := make([]string, len(t.Values))
		for i, value := range t.Values {
			items[i] = next(value)
		}
		return "(" + strings.Join(items, ", ") + ")"
	case *ResultProjection:
		return fmt.Sprintf("%s[%d]", next(t.Value), t.Index)
	case *Application:
		args := make([]string, len(t.Args))
		for i, arg := range t.Args {
			args[i] = next(arg)
		}
		return next(t.Function) + "(" + strings.Join(args, ", ") + ")"
	case *Operation:
		if len(t.Args) == 1 {
			return t.Op.String() + next(t.Args[0])
		}
		return "(" + next(t.Args[0]) + " " + t.Op.String() + " " + next(t.Args[1]) + ")"
	case *Hole, Unknown:
		return "?"
	case *RecordType, *RecordValue, *FieldProjection, *ArrayType, *ArrayValue, *ArrayProjection, *DataType, *ConstructorValue, *Case, *recursor:
		return k.FormatData(t, depth)
	}
	return "?"
}
