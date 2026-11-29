// Package parser parses ccgo source without resolving names or checking types.
// Source units may contain declarations and expressions, including open holes.
package parser

import "go/token"

// Span is a half-open source range. Offsets and columns count bytes.
type Span struct {
	Start token.Position
	End   token.Position
}

func (s Span) Range() Span { return s }

type Node interface {
	Range() Span
}

type Expr interface {
	Node
	expression()
}

type Decl interface {
	Node
	declaration()
}

type Stmt interface {
	Node
	statement()
}

type Pattern interface {
	Node
	pattern()
}

// File preserves source order for declarations and REPL-style expressions.
// Items are declarations or expressions; recovery may also produce Bad nodes.
type File struct {
	Span
	Package     *Ident
	PackageSpan Span
	Items       []Node
	Comments    []Comment
}

type Comment struct {
	Span
	Text string
}

// Bad preserves a malformed source region. It must never be checked as a term.
type Bad struct{ Span }

type Ident struct {
	Span
	Name string
}

// Hole is an occurrence of ?. Each occurrence is a separate open term.
// Its expected type and local context are determined by the typechecker.
type Hole struct{ Span }

type Literal struct {
	Span
	Kind token.Token
	Text string
}

type ParenExpr struct {
	Span
	Value Expr
}

type UnaryExpr struct {
	Span
	Op    token.Token
	Value Expr
}

type BinaryExpr struct {
	Span
	Op          token.Token
	Left, Right Expr
}

// Call retains one argument list; calls are never rewritten as curried calls.
type Call struct {
	Span
	Function Expr
	Args     []Expr
}

type Selector struct {
	Span
	Value Expr
	Field *Ident
}

type Index struct {
	Span
	Value Expr
	Index Expr
}

type ArrayType struct {
	Span
	Length  Expr
	Element Expr
}

// Parameter names may be absent in function types.
type Parameter struct {
	Span
	Name      *Ident
	Type      Expr
	Recursive bool
	RecSpan   *Span
}

type FuncType struct {
	Span
	Params []Parameter
	Result Expr
}

// ResultList preserves the ordered types of multiple function results.
type ResultList struct {
	Span
	Types []Expr
}

type FuncLiteral struct {
	Span
	Signature *FuncType
	Body      *Block
}

type StructType struct {
	Span
	Fields []Field
}

type SumType struct {
	Span
	Alternatives []Field
}

// Result is present only for indexed sum constructors.
type Field struct {
	Span
	Names  []*Ident
	Type   Expr
	Result Expr
}

// CompositeLiteral.Type is nil when its enclosing literal supplies the type.
type CompositeLiteral struct {
	Span
	Type     Expr
	Elements []Element
}

type Element struct {
	Span
	Key   Expr
	Value Expr
}

type Spread struct {
	Span
	Value Expr
}

type TypeDecl struct {
	Span
	Name     *Ident
	Params   []Parameter
	Indices  []Parameter
	Alias    bool
	Universe Expr
	Type     Expr
}

type VarDecl struct {
	Span
	Names  []*Ident
	Type   Expr
	Values []Expr
}

type ImportDecl struct {
	Span
	Specs []ImportSpec
}

// Name is nil for the default package name, or an alias including _ and dot.
type ImportSpec struct {
	Span
	Name *Ident
	Path *Literal
}

// Module is the single module directive in a ccgo.mod file.
type Module struct {
	Span
	Path string
}

// Name may be qualified, as in the generated Nat.Rec signature.
// A nil Body represents a signature without a definition.
type FuncDecl struct {
	Span
	Name      Expr
	Signature *FuncType
	Body      *Block
}

type Block struct {
	Span
	Statements []Stmt
}

type DeclStmt struct {
	Span
	Decl Decl
}

type ExprStmt struct {
	Span
	Value Expr
}

type ReturnStmt struct {
	Span
	Values []Expr
}

// IfExpr and SwitchExpr are value-producing surface forms, including in types.
type IfExpr struct {
	Span
	Condition  Expr
	Then, Else Expr
}

type SwitchExpr struct {
	Span
	Value Expr
	Cases []ExprCase
}

type ExprCase struct {
	Span
	Patterns []Pattern
	Value    Expr
}

type IfStmt struct {
	Span
	Condition Expr
	Then      *Block
	Else      Stmt
}

type AssignStmt struct {
	Span
	Left, Right []Expr
	Op          token.Token
}

type ForStmt struct {
	Span
	Init, Post Stmt
	Condition  Expr
	Body       *Block
}

type BranchStmt struct {
	Span
	Kind token.Token
}

type SwitchStmt struct {
	Span
	Value Expr
	Cases []Case
}

// An empty Patterns list denotes a default case.
type Case struct {
	Span
	Patterns   []Pattern
	Statements []Stmt
}

// Wildcard is an ignored pattern component, never an open proof obligation.
type Wildcard struct{ Span }

// NamePattern is resolved as a binding or a constant by the typechecker.
type NamePattern struct {
	Span
	Name string
}

type LiteralPattern struct {
	Span
	Value Expr
}

type ConstructorPattern struct {
	Span
	Type     Expr
	Elements []PatternElement
}

type PatternElement struct {
	Span
	Key   Expr
	Value Pattern
}

func (*Ident) expression()            {}
func (*Hole) expression()             {}
func (*Literal) expression()          {}
func (*ParenExpr) expression()        {}
func (*UnaryExpr) expression()        {}
func (*BinaryExpr) expression()       {}
func (*Call) expression()             {}
func (*Selector) expression()         {}
func (*Index) expression()            {}
func (*ArrayType) expression()        {}
func (*FuncType) expression()         {}
func (*ResultList) expression()       {}
func (*FuncLiteral) expression()      {}
func (*StructType) expression()       {}
func (*SumType) expression()          {}
func (*CompositeLiteral) expression() {}
func (*Spread) expression()           {}
func (*IfExpr) expression()           {}
func (*SwitchExpr) expression()       {}
func (*TypeDecl) declaration()        {}
func (*VarDecl) declaration()         {}
func (*ImportDecl) declaration()      {}
func (*FuncDecl) declaration()        {}
func (*DeclStmt) statement()          {}
func (*ExprStmt) statement()          {}
func (*ReturnStmt) statement()        {}
func (*SwitchStmt) statement()        {}
func (*IfStmt) statement()            {}
func (*AssignStmt) statement()        {}
func (*ForStmt) statement()           {}
func (*BranchStmt) statement()        {}
func (*Block) statement()             {}
func (*Wildcard) pattern()            {}
func (*NamePattern) pattern()         {}
func (*LiteralPattern) pattern()      {}
func (*ConstructorPattern) pattern()  {}
