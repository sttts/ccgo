package typecheck

import (
	"go/token"
	"math/big"
	"reflect"

	"github.com/sttts/ccgo/parser"
)

func (c *checker) levelExpression(expr parser.Expr, env environment) judgment {
	if ident, ok := expr.(*parser.Ident); ok {
		binding := env.lookup(ident.Name)
		if binding != nil && isLevel(binding.Type) {
			c.info(ident, binding.Type, binding.status, env)
			return judgment{value: binding.value, typ: binding.Type, status: binding.status}
		}
	}
	if expression, ok := expr.(*parser.BinaryExpr); ok && expression.Op == token.ADD {
		left, right := c.levelExpression(expression.Left, env), c.levelExpression(expression.Right, env)
		if n, ok := c.k.Reduce(right.value).(levelConstant); ok {
			return judgment{value: &levelPlus{Base: left.value, Offset: int(n)}, typ: primitive("Level"), status: combine(left.status, right.status)}
		}
		if n, ok := c.k.Reduce(left.value).(levelConstant); ok {
			return judgment{value: &levelPlus{Base: right.value, Offset: int(n)}, typ: primitive("Level"), status: combine(left.status, right.status)}
		}
		c.error(expr.Range(), "universe-level", "a universe offset must be a nonnegative constant")
		return bad()
	}
	value := c.check(expr, primitive("int"), env)
	if value.status != Checked {
		return value
	}
	if integer, ok := c.k.Reduce(value.value).(literal); ok && integer.Type == "int" {
		n, valid := new(big.Int).SetString(integer.Text, 10)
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
			param := parameter{ID: c.fresh(), Name: expr.Name, Type: primitive("Level")}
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
