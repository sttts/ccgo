import CCGo.Source.InductiveDeclCases
import CCGo.Source.InductiveDeclTyping

namespace CCGo.Source.InductiveDeclExamples
open Term

private def trueType : Term X := .pi (.sort 0) (.pi (.var none) (.var (some none)))
private def truth : Term X := .lam (.sort 0) (.lam (.var none) (.var none))

private theorem falseTyped {Γ : Ctx X} : Typing Γ (falseType (X := X)) (.sort 0) :=
  Typing.pi (j := 0) (.sort 0) (.var none)

private theorem trueTyped {Γ : Ctx X} : Typing Γ (trueType (X := X)) (.sort 0) :=
  Typing.pi (j := 0) (.sort 0) (Typing.pi (i := 0) (j := 0) (.var none) (.var (some none)))

private theorem truthTyped {Γ : Ctx X} : Typing Γ (truth (X := X)) trueType :=
  .lam (.sort 0) (.pi (.var none) (.var (some none))) (.lam (.var none) (.var (some none)) (.var none))

-- Empty sum. The normalized shape has no constructors, encoded with a
-- closed empty type. The unused index is fixed to an ordinary well-typed term.
def emptyDecl : InductiveDecl Empty where
  kind := .prop
  indexLevel := 1
  shapeLevel := 0
  shapeSort := 0
  positionSort := 0
  indices := .sort 0
  shapes := falseType
  positions := falseType
  result := trueType
  next := trueType

theorem emptyWF : emptyDecl.WF nil where
  size := by
    intro _ h
    cases h
  shapesSmall := Nat.zero_le _
  positionsSmall := Nat.zero_le _
  indices := .sort 0
  shapes := falseTyped
  positions := falseTyped
  result := trueTyped
  next := trueTyped

theorem emptyAdmissible : emptyDecl.Admissible nil 0 := ⟨emptyWF, rfl⟩

private def test (dom : Term X) : Term X := .lam dom trueType

private theorem testTyped (hd : Typing Γ dom (.sort s)) :
    Typing Γ (test dom) (.pi dom (.sort 0)) :=
  .lam hd (.sort 0) trueTyped

private theorem testTruth (hd : Typing Γ dom (.sort s)) (hx : Typing Γ x dom) :
    Typing Γ truth (.app (test dom) x) :=
  .conv truthTyped (.sym (.beta hd trueTyped hx))

def emptySwitch : emptyDecl.EmptySwitch nil (trueType : Term Empty) where
  omitted :=
    { test := test (.sort 0)
      selects := test falseType
      witness := truth
      reject := .app (.var (some none))
        (.pi (.app (test (.sort 0)) trueType) falseType)
      targetTyped := trueTyped
      testTyped := testTyped (.sort 0)
      selectsTyped := testTyped falseTyped
      witnessTyped := testTruth (.sort 0) trueTyped
      rejectTyped := by
        let Γ := bind (bind nil falseType) (.app (test falseType) (.var none))
        let R : Term (Option (Option Empty)) := .pi (.app (test (.sort 0)) trueType) falseType
        change Typing Γ (.app (.var (some none)) R) R
        have f : Typing Γ (.var (some none)) falseType := .var (some none)
        have h : Typing Γ R (.sort 0) :=
          Typing.pi (i := 0) (j := 0) (.app (testTyped (.sort 0)) trueTyped) falseTyped
        exact .app f h }
  covered := truth
  coveredTyped := by
    change Typing (bind nil falseType) truth (.app (test falseType) (.var none))
    exact testTruth falseTyped (.var none)

-- Uses the source empty switch to rule out a source typing derivation for
-- any term at the empty inductive proposition, even after adding .Rec.
theorem noClosedEmpty (S : TreeHierarchy V) (t : Term (Option (Option (Option Empty)))) :
    ¬ Typing (emptyDecl.recCtx nil 0) t (.app (.var (some (some none))) trueType) := by
  intro ht
  exact emptySwitch.noScrutinee S emptyAdmissible (ρ := Empty.elim) (fun x => nomatch x) ht

end CCGo.Source.InductiveDeclExamples
