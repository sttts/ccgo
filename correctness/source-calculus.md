# Soundness of the dependent source calculus

The judgment `Typing Γ t A` means that the ccgo core term `t` has type `A` in
context `Γ`. All three arguments are source syntax. A variable, a sort, a
dependent function type, a lambda, an application and a local definition
have different constructors. The rules for typing and for typed definitional
equality are defined together, independently of their interpretation.
Source parameter lists are represented by successive binders. The outer
binder of `func(P Prop) P` binds the proposition returned as its result type.
[Syntax and judgments](CCGo/Source/Syntax.lean)

The relative consistency theorem for finite sequences of transparent
definitions reads as follows. Assume a set hierarchy `S`. For every legal
sequence `w` of definitions and every term `t` using those names, the
judgment assigning `t` the Church falsehood is underivable. Lean checks the
following specialization directly.

```lean
import CCGo.Source.World
open CCGo.Source

example (S : SetHierarchy V) (w : @World X Γ σ) (t : Term X) :
    ¬ w.Checks t (.pi (.sort 0) (.var none)) :=
  w.consistent S t
```

## What carries the proof

1. **Binding and substitution.** A valuation assigns objects to source
   variables. Under a binder it extends with the chosen argument. Evaluating
   a capture-avoiding substitution gives the same object as evaluating the
   body in the substituted valuation, including under nested binders.
   [Semantic substitution](CCGo/Source/Semantics.lean)
2. **Typing and conversion.** Simultaneous induction on the two source
   judgments proves `Model.sound` and `Model.equalSound`. The former gives
   membership of the interpreted term in its interpreted type. The latter
   also identifies the two interpreted terms. Thus an accepted conversion
   inside a type preserves membership. The impredicative product rule puts
   every product returning a proposition in sort zero, including products
   quantifying over propositions or higher universes.
   [Derivations](CCGo/Source/Syntax.lean) · [Fundamental theorems](CCGo/Source/Semantics.lean)
3. **An empty interpretation.** In the set model the unique proof object
   is the empty set. A proposition is a subset of the singleton containing
   this object. The empty subset is therefore itself a proposition with
   no proofs. A term of type `func(P Prop) P` would apply to that proposition
   and produce one of its members. [Set model](CCGo/Source/Sets.lean)
4. **Definitions.** Each new declaration may use its predecessors in its type
   and in its body. Both are checked after expanding those predecessors.
   The substitution theorem also proves that a typing derivation treating
   earlier declarations as named variables remains valid after expansion.
   The alias example first names a type, then checks a lambda against that
   name. [Worlds](CCGo/Source/World.lean) · [Source examples](CCGo/Source/Examples.lean)

### Mixing definitions and inductive declarations

`Declarations.consistent` covers finite lists in which transparent definitions
and admissible indexed inductive families can occur in any order. A definition
may use earlier generated constants. An inductive signature may use earlier
definitions, even in the types and indices of recursive fields. Substitution
expands the definitions under those binders. Each family extends the context
with its family name, constructor dispatcher and recursor at the selected
elimination level. The theorem assumes a `TreeHierarchy`. Conversion in these
derivations uses the rules of `Source.Equal`. Adding the recursor's semantic
iota equation to source conversion would require an extended judgment and
a soundness proof for its new rule.

For each such list, `Declarations.sound` constructs a single valuation
validating every term checked in that list. A term at `func(P Prop) P` would
then supply an element of the empty proposition. A checked example first
names the Church falsehood, uses that alias as the constructor shape for an
empty family, and finally gives the generated recursor a transparent alias.
[Mixed declarations](CCGo/Source/Declarations.lean) · [Worked example](CCGo/Source/DeclarationExample.lean)

### Why an assumption about sets appears

`SetHierarchy V` specifies extensional sets with ordered pairs, separation,
power sets, indexed unions and a sequence of transitive universes. Each
universe is closed under the listed small-set operations and belongs to the
next. This is an explicit hypothesis of the all-level theorem. Applying this
theorem requires an instance or an assumption supplying the hierarchy. An
axiom audit reports the constants used by a proof and leaves quantified
hypotheses in its type.

The model constructs dependent functions as traces. The trace of `f` on
`A` contains the pair `(x,z)` whenever `x ∈ A` and `z ∈ f(x)`. Applying the
trace to `x` recovers the set of those `z`. A function returning a proof
therefore has empty trace, which makes impredicativity and proof irrelevance
compatible with the same rule for application. The product of an empty domain
also obeys these rules. The source substitution and fundamental theorems
use zero Lean axioms. The concrete graph interpretation uses Lean's standard
`propext`, `Classical.choice` and `Quot.sound`.
[Trace construction](CCGo/Source/Sets.lean) · [Checked axiom lists](CCGo/Source/Audit.lean)

### Constructed bounded universes

`Universes` constructs two transitive data universes `U0 ∈ U1` from extensional
sets presented by Lean-small well-founded trees. Both universes are closed
under dependent products, power sets, indexed unions and finite path sets.
The syntactic `Fragment.Typing` and `Fragment.Equal` judgments restrict sort
introduction to `Prop : Type(0)` and `Type(0) : Type(1)`. Their erasure into
the original source judgments is proved. A polymorphic identity quantifies
over `Type(0)`, and `Fragment.noClosedChurchFalse` proves consistency of this
fragment without an external hierarchy parameter.
[Construction](CCGo/Source/Universes.lean) · [Bounded source rules](CCGo/Source/UniversesFragment.lean)

`Universes.ConcreteTree` also proves smallness of encoded indexed W-tree
fibers, a dependent recursor and its iota equation in these concrete universes.
Its branches are Lean functions on child positions. This bounded construction
does not supply the original all-level `TreeHierarchy` or a translation of
source inductive declarations. The semantic results use Lean's standard
`propext`, `Classical.choice` and `Quot.sound`.
[Concrete trees](CCGo/Source/UniversesTrees.lean)

## Reduction

`instantiate` proves the source substitution lemma for typing. Substituting
a well-typed argument into a well-typed body produces a term at the substituted
result type. The theorem `zetaPreserves` consequently applies to any typed
outer let-redex, even if its type was changed by conversion.
[Substitution laws](CCGo/Source/Substitution.lean) · [Typing under substitution](CCGo/Source/Preservation.lean)

`preservation` covers the typed computational relation `Step`. Its constructors
include beta, zeta, steps in the function or argument of an application,
steps in a lambda body, and conversion of the expected type. For an argument
step from `x` to `y`, `instCongr` proves the equality of `B[x]` and `B[y]`
needed to keep the application's original type. The beta constructor has
the typing premises for the body and the argument. [Reduction statements](CCGo/Source/Reduction.lean)

For the syntax-only relation `Red`, `rawZetaPreserves` covers let contractions
in every position, including annotations, types and under binders. Its
`ValidContext` premise requires every variable annotation to have a sort in
the context. `rawStepPreserves` covers beta and zeta under the additional,
explicit `PiConversionInjective` premise for typed conversion chains. That
premise remains unproved. `betaWithPiComponents` handles a converted function
type when its domain and codomain conversion paths are supplied.
[Context and regularity](CCGo/Source/SubjectReductionContext.lean) · [Raw preservation](CCGo/Source/SubjectReduction.lean)

### Confluence of computation

The relation `Red` contracts one beta or zeta redex anywhere in a raw term,
including in a type or under a binder. `confluence` proves that any two finite
reduction sequences from the same term can be joined, even for open terms.
The proof develops all the redexes present in the original term. Every
parallel one-step reduct can reach this development in one more parallel
step. Each parallel step can in turn be performed by a finite sequence
of ordinary contractions. [Confluence proof](CCGo/Source/Confluence.lean)

A product can only reduce by reducing its domain and body. Together with
confluence this proves `ComputationalEq.piInjective`. Computationally
convertible products have computationally convertible domains and bodies.
The relation in this theorem consists of beta/zeta conversion. Definitional
proof irrelevance is a separate rule of `Equal`, and data recursors have
additional iota equations. A confluence theorem for all those operations
together and termination for typed terms are further questions.

The checked counterexample `productEqualityNotComputational` gives well-formed
products that are typed-equal by proof irrelevance but not beta/zeta-convertible.
Thus the computational injectivity theorem cannot be transferred directly to
`Equal`. This refutes that transfer, not subject reduction or typed product
injectivity. [Counterexample](CCGo/Source/SubjectReduction.lean)

## Indexed inductives in the set model

A signature fixes an index set, constructor shapes, the child positions of
each shape, and the result and child indices. A tree is represented by the
constructor shape found at each finite path of positions. The observations
determine the tree uniquely. Every code is a subset of one small set of
path–shape pairs. Separation therefore keeps each indexed family in its
declared data universe. This construction assumes that finite lists over a
small set are small, as recorded in `TreeHierarchy`.
[Tree encoding and universe bound](CCGo/Source/InductiveSets.lean)

`recMem` establishes that induction on an encoded tree returns an object in
the dependent motive. The `iota` equation establishes the computation at a
constructor, including the recursive results for exactly its stored
children. For propositional families the tree serves as a witness of
inhabitation and each proof denotes the empty set. A branch can be omitted
when every constructor's result index is distinct from the target for every
choice of its fields. [Data and computation](CCGo/Source/Elimination.lean) · [Propositional families](CCGo/Source/InductiveProps.lean)

### Source declaration extension

`InductiveDecl` gives a normalized raw syntax for one strictly positive indexed
family. Constructor shapes combine a tag and its nonrecursive fields; recursive
children occupy positions whose domains mention only earlier constants.
The well-formedness rules type these expressions in the earlier context.
`WF.bindingsTyped` proves syntactic formation of the generated family,
constructor dispatcher and `.Rec` types, independently of the model.
[Declarations](CCGo/Source/InductiveDecl.lean) · [Generated types](CCGo/Source/InductiveDeclTyping.lean)

`realizeFits` constructs interpretations for the three new bindings while
preserving the old environment. `preservesTyping` then proves semantic type
correctness for subsequent source derivations, relative to `TreeHierarchy`.
`declIota` is a computation equality of model values. It is not an additional
conversion constructor of `Source.Equal`. Propositional recursors in this
declaration fragment eliminate into `Prop`.
[Realization](CCGo/Source/InductiveDeclRealize.lean) · [Recursor values](CCGo/Source/InductiveDeclValues.lean)

A `CaseOmission` certificate supplies a typed predicate, evidence at the target
and a refutation for every selected constructor shape. Its soundness respects
proof irrelevance. The examples derive a source-level impossibility result
for an empty sum and an empty switch. The Vec example constructs a fitting
earlier environment, uses exactly the finite unary natural-number encodings,
and proves Nil/Cons membership and exclusion of Nil at a successor index.
[Omissions](CCGo/Source/InductiveDeclCases.lean) · [Empty sum](CCGo/Source/InductiveDeclExamples.lean) · [Vec](CCGo/Source/InductiveDeclVec.lean)

The translation of arbitrary Go-style inductive declarations to this
normalized syntax remains separate work. The Go elaborator, primitives,
arbitrary nested patterns and termination checker also have their own
verification questions.
