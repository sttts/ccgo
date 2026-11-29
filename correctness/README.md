# A Lean model of the ccgo logic

The [dependent source calculus](source-calculus.md) has its own terms, typing
and conversion rules, and a relative consistency theorem for transparent
definitions over a set hierarchy.

The formula-level theorem is `CCGo.Logic.sound`. For every derivation `Γ ⊢ A` in
the rules of `Derives` and every interpretation that satisfies the assumptions
in `Γ`, the interpretation of `A` holds in Lean. The proof is by induction
on the derivation. In particular the empty context cannot derive any of these
three forms of falsehood.

- `consistent` covers the empty proposition in the formula grammar.
- `churchConsistent` covers ccgo's `func(P Prop) P`.
- `emptySumConsistent` covers `type False = Prop sum {}` and, more generally,
  an indexed proposition at an index excluded by all its constructors.

These are relative consistency results for the formal rules. They rely on
Lean's kernel. The default build checks that these theorems use zero axioms,
including Lean library axioms, and that the examples still typecheck.

## Reproduce

Run from the repository root with the toolchain specified in
[lean-toolchain](lean-toolchain).

```sh
cd correctness
lake build
lake env leanchecker --fresh CCGo
```

The project has no external package dependencies. The build checks the
examples and the axiom assertions in the root module. The last command
replays the compiled declarations and their imports through Lean's kernel.
[Axiom assertions](CCGo.lean)

For a walkthrough of a derivation, substitution under a quantifier, and
the three consistency results, read [the soundness proof](soundness.md).
For the original ccgo failure modes and the Lean statements that explain
them, read [the three counterexamples](counterexamples.md).

## Correspondence with ccgo

| Rules in the language | Interpretation and checked statements |
| --- | --- |
| Contexts, variables, substitution, universes, dependent function types | [Dependent.lean](CCGo/Dependent.lean) interprets a context as its environments and a term as a function returning an inhabitant of the required type in each environment. Substitution is composition. `Prop` maps to `Sort 0`, `Type(i)` to `Sort (i+1)`, and the universe of a dependent function is `imax`. A source parameter list becomes successive binders in the interpretation. Source application supplies the whole argument list. |
| Definitional equality and propositional equality | The model uses Lean conversion for transparent definitions, beta reduction, local bindings, record projections, induction on constructors, and proof irrelevance. The beta, zeta, projection and recursor equations have reflexivity proofs. Explicit transport uses equality elimination. |
| Impredicative logic | [Logic.lean](CCGo/Logic.lean) defines formulas and derivations, independently of the semantics. It includes implication, conjunction, disjunction, quantification over propositions, value quantifiers, existential elimination into propositions, equality transport, and indexed propositional constructors and cases. Renaming and capture-avoiding substitution preserve the meaning of formulas under binders. |
| Positive and indexed inductives | [Positive.lean](CCGo/Positive.lean) interprets constants, recursive occurrences, dependent sums over previously chosen data, and positive function results. [Inductive.lean](CCGo/Inductive.lean) gives the constructor and recursor rules for their indexed signatures. Data allows a dependent motive in any sort. A general propositional family allows a propositional motive. Empty propositions, equality and eligible singletons have separate large eliminators. For an indexed singleton the constructor may also copy data directly into the index. |
| Omitted cases and structural recursion | To omit a constructor by index clash, every choice of its fields must give an index unequal to the target. [Recursion.lean](CCGo/Recursion.lean) proves well-foundedness of descent through one or more stored recursive children, including children at different indices. |

## Scope of the result

`Derives` is a derivation system for the logical fragment. The dependent
type and inductive modules give interpretations of additional rule schemas.
Value domains and atomic predicates in formulas are parameters supplied by
the model. An end-to-end theorem for all of [LANGUAGE.md](../LANGUAGE.md)
would also need a single source typing and conversion judgment covering
arbitrary declarations, together with a sound translation of each rule.
In particular, the current inductive descriptions compute result indices
from the nonrecursive shape; dependencies on recursive values themselves
need a richer description. Source-level nested patterns, primitive operations,
and the general lowering of nested inductive declarations are also outside
the derivation theorem.

The formula model uses Lean computation. The dependent source calculus also
proves type preservation for a typed computational relation and for outer let
contractions. Its beta/zeta reduction is confluent on all raw terms.
The following properties for the full ccgo reduction relation
remain separate goals. [Reduction theorem and scope](source-calculus.md#reduction)

| Property | What a proof would establish for well-typed ccgo terms |
| --- | --- |
| Subject reduction | If `Γ ⊢ t : A` and `t → t′`, then `Γ ⊢ t′ : A`. |
| Confluence | Two reductions from the same term can be continued to a common reduct. |
| Weak normalization | Every term has at least one reduction sequence reaching a normal form. |
| Strong normalization | Every reduction sequence from a term terminates. |
