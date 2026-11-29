# How the soundness proof works

Take the ccgo type `func(P Prop, p P) P`. To inhabit it, choose an arbitrary
proposition `P`, assume `p : P`, and return `p`. This proof uses three rules.
The Lean fragment records each application as a constructor of `Derives`.
In the example below, `none` names the nearest bound proposition and
`.head _` picks the newest proof assumption.

```lean
import CCGo
open CCGo.Logic

example : Derives ([] : List (Formula.{0} 0)) (.allProp (.imp (.var none) (.var none))) :=
  .propI (.impI (.hyp (.head _)))
```

Here `propI` binds the proposition, `impI` extends the list of assumptions,
and `hyp` uses its first entry. Removing the implication from the statement
also removes the step that placed `P` among the assumptions. The consistency
proof below explains why no other derivation can then produce `∀ P, P` from
the empty context. [Formulas and proof rules](CCGo/Logic.lean)

## From rules to a Lean proof

`Formula.holds` gives each formula a meaning under a valuation `ρ`, which
assigns a Lean proposition to every free proposition variable. An implication
means a function from evidence of its premise to evidence of its conclusion.
Quantification over propositions ranges over Lean's `Prop`, including the
meaning of any formula we might use to instantiate the quantifier.

The theorem `sound` takes a derivation of `A` from assumptions `Γ`, a valuation,
and evidence that every assumption holds at that valuation. It constructs
evidence for `A` by induction on the last rule used. Three cases explain
where the proof does work.

- **Implication introduction.** Assume evidence for the premise. Extend the
  interpretation of the context with that evidence and apply the induction
  hypothesis to the body. The resulting Lean function interprets the implication.
- **Proposition instantiation.** Given a proof of `∀ P, B`, apply its meaning
  to the meaning of the chosen formula `A`. The syntax-level result is
  `B[A/P]`. The lemma `substHolds` identifies these two meanings even when
  `B` contains another quantifier. Its binder case uses `renameHolds` to keep
  the free variables of `A` free.
- **A switch on indexed evidence.** Evidence at index `i` has a constructor,
  a payload and evidence for its recursive children. Exposing that constructor
  gives its result index equal to `i`. The matching branch can therefore be
  applied with evidence for its child assumptions. Every constructor that can
  produce `i` needs such a branch. [Soundness and substitution](CCGo/Logic.lean)

## Why an empty context cannot prove falsehood

`closedSound` specializes the theorem to a closed formula and an empty list
of assumptions. There are no free variables to interpret. The three
consistency results use its conclusion in different ways.

| Suppose a closed derivation proves… | What follows in Lean |
| --- | --- |
| The formula `bot` | Its meaning is Lean's `False` by definition. |
| The ccgo type `func(P Prop) P` | Its meaning gives evidence of every proposition. Instantiate it with Lean's `False`. |
| An indexed proposition at a target excluded by every constructor | Its meaning supplies constructor evidence at that target. The exclusion for that constructor contradicts the equality of the result index and the target. A sum with no constructors satisfies the exclusion premise vacuously. |

Lean checks the arguments for arbitrary derivations. The axiom audit in the
default build checks their transitive dependencies, so introducing a `sorry`
in a lemma on which soundness depends would fail the build.
[Proofs](CCGo/Logic.lean) · [Axiom audit](CCGo.lean) · [Scope of the model](README.md#scope-of-the-result)
