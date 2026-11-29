package tactic

import (
	"reflect"

	"github.com/sttts/ccgo/parser"
)

func cloneValues(values []Value) []Value {
	out := append([]Value(nil), values...)
	for i := range out {
		out[i].Items = cloneValues(out[i].Items)
		if out[i].Block != nil {
			expr := Syntax(&parser.ByExpr{Body: out[i].Block}).Syntax().(*parser.ByExpr)
			out[i].Block = expr.Body
		}
	}
	return out
}

// Syntax snapshots preserve scope marks through expression builders while
// keeping mutable parser trees outside the immutable host representation.
func cloneSyntax(node parser.Expr, scopes map[parser.Expr]uint64) (parser.Expr, map[parser.Expr]uint64) {
	if node == nil {
		return nil, nil
	}
	marks := map[parser.Expr]uint64{}
	var clone func(reflect.Value) reflect.Value
	clone = func(v reflect.Value) reflect.Value {
		switch v.Kind() {
		case reflect.Interface:
			if v.IsNil() {
				return reflect.Zero(v.Type())
			}
			out := reflect.New(v.Type()).Elem()
			out.Set(clone(v.Elem()))
			return out
		case reflect.Pointer:
			if v.IsNil() {
				return reflect.Zero(v.Type())
			}
			out := reflect.New(v.Type().Elem())
			out.Elem().Set(clone(v.Elem()))
			if expr, ok := v.Interface().(parser.Expr); ok {
				if mark, exists := scopes[expr]; exists {
					marks[out.Interface().(parser.Expr)] = mark
				}
			}
			return out
		case reflect.Struct:
			out := reflect.New(v.Type()).Elem()
			for i := 0; i < v.NumField(); i++ {
				out.Field(i).Set(clone(v.Field(i)))
			}
			return out
		case reflect.Slice:
			if v.IsNil() {
				return reflect.Zero(v.Type())
			}
			out := reflect.MakeSlice(v.Type(), v.Len(), v.Len())
			for i := 0; i < v.Len(); i++ {
				out.Index(i).Set(clone(v.Index(i)))
			}
			return out
		}
		return v
	}
	return clone(reflect.ValueOf(node)).Interface().(parser.Expr), marks
}
