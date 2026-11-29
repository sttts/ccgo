# Three ways a purported proof of False went wrong

Each case below once produced a closed ccgo term of an empty type. The Go
regression tests run the source programs. The Lean theorems explain which
mathematical obligation rules out each purported proof.

## Calling an identity function inside a recursive call

A constructor stored two fields inside a record, an empty array of potential
children and a polymorphic identity function `Id`. Its branch called
`Loop(b.Id(D, t))` on the original argument `t`. One can construct such a
node without supplying any recursive children. At that node the call reduces
to `Loop(t)` again. Accepting the definition with result type `func(P Prop) P`
let a caller claim a proof of any proposition, including the empty sum.

In Lean, `ChildOf` requires a position in the constructor and the child
stored there. `Below` follows one or more such edges. Induction on nodes
proves that this relation is well-founded, and `noSelfCall` proves that
`Below σ t t` is impossible. For a vector, `tailDecreases` exhibits the edge
from a cons cell to its tail even though the tail has a different length
index. The Go test `TestRecursiveArgumentCannotComeFromAnUnrelatedFunctionField`
exercises the original call. [Structural recursion](CCGo/Recursion.lean) · [Vector proof](CCGo/Examples.lean) · [Go regression](../typecheck/data_test.go)

## Omitting a constructor because two proof indices look different

The constructor `Found` returns a value of `Mark` with Boolean index `!n`
and proof index `Bit.left ()`. The target asks for Boolean index `true` and
proof index `Bit.right ()`. Set `n = false`. The Booleans now coincide, and
both proof fields inhabit the **same** proposition `Bit true`. Proof
irrelevance makes them definitionally equal. Consequently `Found false`
inhabits the target. An empty `switch` on that target would turn this
constructor into a proof of falsehood.

The rule `Excluded` requires the result index to differ from the target for
**every** choice of payload. The theorem `foundCannotBeExcluded` refutes
that premise by the choice `false`. The theorem `noEmptySwitch` rules out the
resulting implication in the derivation system. For comparison, `onlyFalse`
has one constructor whose Boolean index is always `false`, and `trueExcluded`
proves its exclusion at `true`. The Go test `TestIndexedBranchesRespectProofIrrelevance`
also checks dependent record fields and an open universe level.
[Exclusion rule](CCGo/Inductive.lean) · [Both index cases](CCGo/Examples.lean) · [Go regression](../typecheck/conversion_test.go)

## Unpacking a generic Box after specializing its payload type

A constructor `Mk A` stores one value of type `A`. A generic branch that binds
this value must return it whole when `A` is later instantiated with a record.
The failing reduction split that record and returned its first field. Consider
the nested value in the regression, with `x.X.Flag = false` and
`x.X.First.Flag = true`. Returning the wrong record made a subsequent field
projection select the other Boolean. A predicate choosing between `True` and
`False` on that flag then appeared to change its answer on a trip through
`Box`.

The Lean theorem `boxIota` proves `unpack (pack a) = a` by reflexivity for
arbitrary `A` and `a`. Thus `boxLaw` can reuse a proof of `P a` at
`P (unpack (pack a))`. The nested-record example checks that the selected flag
is `false`. For the strictly positive payload grammar, `Payload.roundTrip`
also proves preservation under packing and unpacking, comparing function
fields pointwise. The Go test `TestGenericConstructorCasesPreservePayloadInDependentTypes`
checks both `switch` and the generated `Box.Rec` with the nested record.
[Box example](CCGo/Examples.lean) · [General payload theorem](CCGo/Positive.lean) · [Go regression](../typecheck/data_test.go)
