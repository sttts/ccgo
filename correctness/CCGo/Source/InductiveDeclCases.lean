import CCGo.Source.InductiveDeclRealize

namespace CCGo.Source
open Term

def falseType : Term X := churchFalse.ren Empty.elim

namespace Model

theorem noFalseMember (M : Model V) (ρ : X → V) (v : V) :
    ¬ M.mem v (M.eval falseType ρ) := by
  intro h
  exact M.noMember _ (M.appMem (b := id) h M.emptyProp)

end Model

namespace InductiveDecl

-- An omission certificate supplies a typed predicate of indices, evidence
-- at the target, and a refutation at every shape assigned to the case.
-- The selector allows restricting to one constructor inside a tagged shape.
structure CaseOmission (Γ : Ctx X) (d : InductiveDecl X) (target : Term X) where
  test : Term X
  selects : Term X
  witness : Term X
  reject : Term (Option (Option X))
  targetTyped : Typing Γ target d.indices
  testTyped : Typing Γ test (.pi d.indices (.sort 0))
  selectsTyped : Typing Γ selects (.pi d.shapes (.sort 0))
  witnessTyped : Typing Γ witness (.app test target)
  rejectTyped :
    Typing (bind (bind Γ d.shapes) (.app (selects.ren some) (.var none))) reject
      (.pi (.app ((test.ren some).ren some) (d.result.ren some)) falseType)

variable {V : Type u} (S : TreeHierarchy V)
local notation "M" => S.toSetHierarchy.model

-- The proof arguments are typed in source contexts. Equality here is
-- equality of interpreted indices, including equality forced by proof
-- irrelevance. Different syntax or apparent constructor heads do not suffice.
theorem CaseOmission.excludes {d : InductiveDecl X} {Γ : Ctx X} {target : Term X}
    (o : d.CaseOmission Γ target) (fit : (M).Fits Γ ρ)
    {a q : V} (ha : S.mem a (d.signature M ρ).shapes)
    (hq : S.mem q (S.applyGraph ((M).eval o.selects ρ) a)) :
    (d.signature M ρ).result a ≠ (M).eval target ρ := by
  intro same
  have shapeFit := (M).fitsBind fit ha
  have selectEq := (M).evalRen o.selects some (extend a ρ) ρ (fun _ => rfl)
  have hq' : S.mem q ((M).eval (.app (o.selects.ren some) (.var none)) (extend a ρ)) := by
    rw [Model.eval, selectEq]
    exact hq
  have reject := (M).sound o.rejectTyped _ ((M).fitsBind shapeFit hq')
  have witness := (M).sound o.witnessTyped _ fit
  have reduce {Y : Type} (t : Term Y) (r : Y → V) (v : V) :
      (M).eval (t.ren some) (extend v r) = (M).eval t r :=
    (M).evalRen t some _ _ (fun _ => rfl)
  rw [Model.eval, Model.eval, reduce, reduce, reduce] at reject
  have hw : S.mem ((M).eval o.witness ρ)
      (S.applyGraph ((M).eval o.test ρ) ((M).eval d.result (extend a ρ))) := by
    change (M).eval d.result (extend a ρ) = (M).eval target ρ at same
    rw [same]
    exact witness
  exact (M).noFalseMember _ _ ((M).appMem (b := fun w => (M).eval falseType
    (extend w (extend q (extend a ρ)))) reject hw)

-- An empty switch is valid when the certificate rejects every shape.
-- A separate source premise produces selector evidence uniformly in the shape.
structure EmptySwitch (Γ : Ctx X) (d : InductiveDecl X) (target : Term X) where
  omitted : d.CaseOmission Γ target
  covered : Term (Option X)
  coveredTyped : Typing (bind Γ d.shapes) covered (.app (omitted.selects.ren some) (.var none))

theorem noValueAt {d : SignatureValue V} {k i x}
    (excluded : ∀ a, S.mem a d.shapes → d.result a ≠ i) :
    ¬ S.mem x (S.declFiber d k i) := by
  intro hx
  have none := S.excluded d excluded
  apply none
  cases k with
  | data =>
    obtain ⟨t, hgood, hidx, _⟩ := S.member.mp hx
    exact ⟨t, hgood, hidx⟩
  | prop => exact (S.memSep.mp hx).2

theorem EmptySwitch.sound {d : InductiveDecl X} {Γ : Ctx X} {target : Term X}
    (e : d.EmptySwitch Γ target) (fit : (M).Fits Γ ρ) (x : V) :
    ¬ S.mem x (S.declFiber (d.signature M ρ) d.kind ((M).eval target ρ)) := by
  apply noValueAt S
  intro a ha
  apply e.omitted.excludes S fit ha
  have h := (M).sound e.coveredTyped _ ((M).fitsBind fit ha)
  rw [Model.eval, (M).evalRen e.omitted.selects some (extend a ρ) ρ (fun _ => rfl)] at h
  exact h

theorem EmptySwitch.noScrutinee {d : InductiveDecl X} {Γ : Ctx X} {target : Term X}
    (e : d.EmptySwitch Γ target) (ok : d.Admissible Γ level) (fit : (M).Fits Γ ρ)
    (ht : Typing (d.recCtx Γ level) t (.app (.var (some (some none)))
      (target.ren (fun x => some (some (some x)))))) : False := by
  have h := d.preservesTyping S ok fit ht
  have atTarget := (M).sound e.omitted.targetTyped _ fit
  change S.mem ((M).eval target ρ) (d.signature M ρ).indices at atTarget
  have rwTarget := (M).evalRen target (fun x => some (some (some x)))
    (d.realize S ρ level) ρ (fun _ => rfl)
  have applyFamily := S.beta (f := S.declFiber (d.signature M ρ) d.kind) atTarget
  rw [Model.eval, rwTarget] at h
  change S.mem _ (S.applyGraph (S.familyValue (d.signature M ρ) d.kind) _) at h
  rw [TreeHierarchy.familyValue, applyFamily] at h
  exact e.sound S fit _ h

end InductiveDecl
end CCGo.Source
