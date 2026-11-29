// Package tactic supplies the Lean Go host interface. Handlers construct syntax
// through a transaction-scoped Context; only the checker can accept a proof.
package tactic

import (
	"fmt"
	"go/token"
	"strconv"
	"sync/atomic"

	"github.com/sttts/ccgo/parser"
)

type Handler func(*Context, Arguments) error
type Category string

const (
	BinderCategory Category = "Binder"
	Term           Category = "Term"
	TypeExpr       Category = "TypeExpr"
	Tactics        Category = "Tactics"
	String         Category = "String"
	Bool           Category = "Bool"
	Nat            Category = "Nat"
)

func List(element Category) Category { return Category("List(" + string(element) + ")") }

// Binder has an opaque identity, independent of its suggested display name.
type Binder struct{ key, name string }

var binderIDs atomic.Uint64

func NewBinder(name string) Binder {
	return Binder{key: fmt.Sprintf("$binder%d", binderIDs.Add(1)), name: name}
}
func (b Binder) Key() string  { return b.key }
func (b Binder) Name() string { return b.name }

// Expr is syntax, never a certified kernel value.
type Expr struct {
	node   parser.Expr
	scopes map[parser.Expr]uint64
}

func Syntax(node parser.Expr) Expr { copied, _ := cloneSyntax(node, nil); return Expr{node: copied} }
func ScopedSyntax(node parser.Expr, scope uint64) Expr {
	e := Syntax(node)
	e.scopes = map[parser.Expr]uint64{e.node: scope}
	return e
}
func (e Expr) Syntax() parser.Expr                             { node, _ := e.Snapshot(); return node }
func (e Expr) Snapshot() (parser.Expr, map[parser.Expr]uint64) { return cloneSyntax(e.node, e.scopes) }
func Ref(b Binder) Expr                                        { return Syntax(&parser.Ident{Name: b.key, DisplayName: b.name}) }
func Hole() Expr                                               { return Syntax(&parser.Hole{}) }
func Ident(name string) Expr                                   { return Syntax(&parser.Ident{Name: name}) }
func Integer(n int64) Expr {
	return Syntax(&parser.Literal{Kind: token.INT, Text: strconv.FormatInt(n, 10)})
}
func Apply(f Expr, args ...Expr) Expr {
	call := &parser.Call{Function: f.node}
	scopes := map[parser.Expr]uint64{}
	for node, scope := range f.scopes {
		scopes[node] = scope
	}
	for _, arg := range args {
		call.Args = append(call.Args, arg.node)
		for node, scope := range arg.scopes {
			scopes[node] = scope
		}
	}
	return Expr{node: call, scopes: scopes}
}

type Parameter struct {
	Binder Binder
	Type   Expr
}

func Lambda(params []Parameter, result, body Expr) Expr {
	signature := &parser.FuncType{Result: result.node}
	for _, p := range params {
		signature.Params = append(signature.Params, parser.Parameter{Name: &parser.Ident{Name: p.Binder.key, DisplayName: p.Binder.name}, Type: p.Type.node})
	}
	scopes := map[parser.Expr]uint64{}
	for node, scope := range result.scopes {
		scopes[node] = scope
	}
	for node, scope := range body.scopes {
		scopes[node] = scope
	}
	for _, p := range params {
		for node, scope := range p.Type.scopes {
			scopes[node] = scope
		}
	}
	return Expr{node: &parser.FuncLiteral{Signature: signature, Body: &parser.Block{Statements: []parser.Stmt{&parser.ReturnStmt{Values: []parser.Expr{body.node}}}}}, scopes: scopes}
}

// Goal handles and context snapshots are read-only, session-local capabilities.
type Goal struct {
	id              uint64
	handle          *byte
	Label, Expected string
	Context         []Binding
}

func NewGoal(id uint64, label, expected string, bindings []Binding) Goal {
	return Goal{id: id, handle: new(byte), Label: label, Expected: expected, Context: append([]Binding(nil), bindings...)}
}
func (g Goal) ID() uint64           { return g.id }
func (g Goal) Same(other Goal) bool { return g.handle != nil && g.handle == other.handle }
func (g Goal) WithState(label, expected string, bindings []Binding) Goal {
	g.Label, g.Expected, g.Context = label, expected, append([]Binding(nil), bindings...)
	return g
}

type Binding struct {
	Name, Type string
	Binder     Binder
}
type Value struct {
	Category Category
	Source   string
	Binder   Binder
	Expr     Expr
	Text     string
	Boolean  bool
	Number   uint64
	Items    []Value
	Block    *parser.TacticBlock
}
type Arguments struct{ values []Value }

func NewArguments(values []Value) Arguments {
	return Arguments{values: cloneValues(values)}
}
func (a Arguments) Len() int           { return len(a.values) }
func (a Arguments) At(index int) Value { return cloneValues(a.values[index : index+1])[0] }

// Driver is the checked-operation boundary implemented by the elaborator.
// Implementing it does not grant access to another Context or its kernel.
type Driver interface {
	Execute(string, ...Value) error
	Goals() ([]Goal, error)
	Focus(Goal, func() error) error
}
type Context struct {
	driver Driver
	active bool
}

func NewContext(driver Driver) *Context { return &Context{driver: driver, active: true} }
func (c *Context) Close()               { c.active = false }
func (c *Context) valid() error {
	if c == nil || !c.active {
		return fmt.Errorf("expired tactic context")
	}
	return nil
}
func (c *Context) FreshBinder(name string) Binder { return NewBinder(name) }
func (c *Context) execute(name string, args ...Value) error {
	if err := c.valid(); err != nil {
		return err
	}
	return c.driver.Execute(name, args...)
}
func (c *Context) Intro(names ...Binder) error {
	args := make([]Value, len(names))
	for i, b := range names {
		args[i] = Value{Category: BinderCategory, Binder: b}
	}
	return c.execute("intro", args...)
}
func (c *Context) Exact(e Expr) error  { return c.execute("exact", Value{Category: Term, Expr: e}) }
func (c *Context) Refine(e Expr) error { return c.execute("refine", Value{Category: Term, Expr: e}) }
func (c *Context) Apply(e Expr) error  { return c.execute("apply", Value{Category: Term, Expr: e}) }
func (c *Context) Show(e Expr) error   { return c.execute("show", Value{Category: TypeExpr, Expr: e}) }
func (c *Context) Have(name Binder, proposition, proof Expr) error {
	return c.execute("have", Value{Category: BinderCategory, Binder: name}, Value{Category: TypeExpr, Expr: proposition}, Value{Category: Term, Expr: proof})
}
func (c *Context) Assumption() error           { return c.execute("assumption") }
func (c *Context) Run(block Value) error       { return c.execute("run", block) }
func (c *Context) First(blocks ...Value) error { return c.execute("first", blocks...) }
func (c *Context) Try(block Value) error       { return c.execute("try", block) }
func (c *Context) AllGoals(block Value) error  { return c.execute("allGoals", block) }
func (c *Context) Fail(message string) error {
	return c.execute("fail", Value{Category: String, Text: message})
}
func (c *Context) Goals() ([]Goal, error) {
	if err := c.valid(); err != nil {
		return nil, err
	}
	return c.driver.Goals()
}

func (c *Context) Checkpoint() error { return c.execute("checkpoint") }
func (c *Context) Focus(goal Goal, body func() error) error {
	if err := c.valid(); err != nil {
		return err
	}
	return c.driver.Focus(goal, body)
}
