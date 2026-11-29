import CCGo.Source.World
import CCGo.Source.Reduction
import CCGo.Source.InductiveProps

namespace CCGo.Source.Examples

-- func(A Sort(i), a A) A { return a }. In the result type the new a
-- binder is in scope, so some none still refers to A.
def identityType (i : Nat) : Term X :=
  .pi (.sort i) (.pi (.var none) (.var (some none)))

def identityTerm (i : Nat) : Term X :=
  .lam (.sort i) (.lam (.var none) (.var none))

theorem identityFormation (Γ : Ctx X) (i : Nat) :
    Typing Γ (identityType i) (.sort (piLevel (i+1) (piLevel i i))) :=
  .pi (.sort i) (.pi (.var none) (.var (some none)))

theorem identityTyped (Γ : Ctx X) (i : Nat) : Typing Γ (identityTerm i) (identityType i) :=
  .lam (.sort i) (.pi (.var none) (.var (some none)))
    (.lam (.var none) (.var (some none)) (.var none))

theorem falseIsProp : Typing nil churchFalse (.sort 0) := Typing.pi (j := 0) (.sort 0) (.var none)

-- Instantiate Type-level identity with Prop, then pass the Church falsehood
-- as a proposition. The expression computes a type and is itself well typed.
def throughIdentity : Term Empty := .app (.app (identityTerm 1) (.sort 0)) churchFalse

theorem specializes : Equal nil throughIdentity churchFalse (.sort 0) := by
  have outer : Equal nil (.app (identityTerm 1) (.sort 0)) (.lam (.sort 0) (.var none))
      (.pi (.sort 0) (.sort 0)) :=
    .beta (.sort 1) (.lam (.var none) (.var (some none)) (.var none)) (.sort 0)
  have appEq : Equal nil throughIdentity (.app (.lam (.sort 0) (.var none)) churchFalse) (.sort 0) :=
    .app outer (.refl falseIsProp)
  exact .trans appEq (.beta (.sort 0) (.var none) falseIsProp)

-- Equality between proofs does not collapse the propositions themselves.
theorem falseDiffersFromIdentity (S : SetHierarchy V) :
    ¬ Equal nil churchFalse (identityType 0) (.sort 0) := by
  intro e
  exact S.consistent _ (.conv (identityTyped nil 0) (.sym e))

-- A transparent type alias followed by a definition using it. Closing both
-- names replaces the term by the original identity at its original type.
def withAlias := World.empty.define (.sort 0) (identityType 0) (.sort 0) (identityFormation nil 0)
example : withAlias.close none = identityType 0 := rfl

def withProof := withAlias.define (.var none) (identityTerm 0)
  (identityFormation nil 0) (identityTyped nil 0)
example : withProof.close none = identityTerm 0 := rfl
example (S : SetHierarchy V) (t) : ¬ withProof.Checks t (.pi (.sort 0) (.var none)) := withProof.consistent S t

-- A computational step in the argument changes a dependent result type.
-- The preservation proof transports the new application back to b[x].
example (ha : Typing Γ a (.sort i)) (hb : Typing (bind Γ a) b (.sort j))
    (hf : Typing Γ f (.pi a b)) (hx : Step Γ x y a) :
    Typing Γ (.app f y) (b.inst x) := (preservation (.arg ha hb hf hx)).2.1

end CCGo.Source.Examples
