import CCGo.Source.InductiveDeclValues

namespace CCGo.Source
open Term

namespace Model
variable {V : Type u} (M : Model V)

private theorem evalWeak (t : Term X) (ρ : X → V) (v : V) :
    M.eval (t.ren some) (extend v ρ) = M.eval t ρ :=
  M.evalRen t some _ ρ (fun _ => rfl)

private theorem evalWeakUnder (t : Term (Option X)) (ρ : X → V) (v x : V) :
    M.eval (t.ren (Option.map some)) (extend x (extend v ρ)) = M.eval t (extend x ρ) :=
  M.evalRen t _ _ _ (Option.rec rfl (fun _ => rfl))

private theorem evalWeakUnderTwo (t : Term (Option (Option X))) (ρ : X → V) (v x y : V) :
    M.eval (t.ren (Option.map (Option.map some))) (extend y (extend x (extend v ρ))) =
      M.eval t (extend y (extend x ρ)) :=
  M.evalRen t _ _ _ (Option.rec rfl (Option.rec rfl (fun _ => rfl)))

private theorem evalWeakThree (t : Term X) (ρ : X → V) (v a b : V) :
    M.eval (t.ren (fun x => some (some (some x)))) (extend b (extend a (extend v ρ))) = M.eval t ρ :=
  M.evalRen t _ _ _ (fun _ => rfl)

end Model

namespace InductiveDecl
variable {V : Type u} (S : TreeHierarchy V)
local notation "M" => S.toSetHierarchy.model

private theorem modelApp : (M).app = S.applyGraph := rfl

private theorem signatureWeak (d : InductiveDecl X) (ρ : X → V) (v : V) :
    (d.ren some).signature M (extend v ρ) = d.signature M ρ := by
  simp only [signature, ren, Model.evalWeak, Model.evalWeakUnder, Model.evalWeakUnderTwo]

private theorem sortSmall (h : S.mem a (S.sort j)) (bound : j ≤ level + 1) : S.mem a (S.U level) := by
  cases j with
  | zero => exact S.liftSmall (S.transitive (S.sortMem 0) h) (Nat.zero_le _)
  | succ j => exact S.liftSmall h (Nat.le_of_succ_le_succ bound)

theorem WF.typedSignature {d : InductiveDecl X} {Γ : Ctx X} (wf : d.WF Γ) (h : (M).Fits Γ ρ) :
    S.TypedSignature (d.signature M ρ) d.shapeLevel := by
  refine ⟨sortSmall S ((M).sound wf.shapes _ h) wf.shapesSmall, ?_, ?_, ?_⟩
  · intro a ha
    exact sortSmall S ((M).sound wf.positions _ ((M).fitsBind h ha)) wf.positionsSmall
  · intro a ha
    have h' := (M).sound wf.result _ ((M).fitsBind h ha)
    rw [Model.evalWeak] at h'
    exact h'
  · intro a ha j hj
    have h' := (M).sound wf.next _ ((M).fitsBind ((M).fitsBind h ha) hj)
    rw [Model.evalWeak, Model.evalWeak] at h'
    exact h'

private theorem evalFamilyBinder (d : InductiveDecl X) (ρ : X → V) :
    (M).eval d.familyType ρ = S.product (d.signature M ρ).indices (fun _ => S.sort d.kind.level) :=
  rfl

private theorem evalChildBinder (d : InductiveDecl X) (ρ : X → V) {F : Term X}
    (hf : (M).eval F ρ = S.familyValue (d.signature M ρ) d.kind)
    (w : S.TypedSignature (d.signature M ρ) d.shapeLevel) {a} (ha : S.mem a (d.signature M ρ).shapes) :
    (M).eval (d.childType F) (extend a ρ) = S.childDomain (d.signature M ρ) d.kind a := by
  simp only [childType, TreeHierarchy.childDomain, Model.eval, Model.evalWeak, hf]
  apply S.productExt
  intro j hj
  exact S.beta (w.next a ha j hj)

private theorem evalCtorBinder (d : InductiveDecl X) (ρ : X → V) {F : Term X}
    (hf : (M).eval F ρ = S.familyValue (d.signature M ρ) d.kind)
    (w : S.TypedSignature (d.signature M ρ) d.shapeLevel) :
    (M).eval (d.ctorType F) ρ =
      S.product (d.signature M ρ).shapes (fun a => S.product (S.childDomain (d.signature M ρ) d.kind a)
        (fun _ => S.declFiber (d.signature M ρ) d.kind ((d.signature M ρ).result a))) := by
  change S.product (d.signature M ρ).shapes _ = _
  apply S.productExt
  intro a ha
  simp only [Model.eval, Model.evalWeak, evalChildBinder S d ρ hf w ha, hf, modelApp]
  have h := w.result a ha
  change S.mem ((M).eval d.result (extend a ρ)) _ at h
  rw [TreeHierarchy.familyValue, S.beta h]
  rfl

private theorem evalMotiveBinder (d : InductiveDecl X) (ρ : X → V) {F : Term X}
    (hf : (M).eval F ρ = S.familyValue (d.signature M ρ) d.kind) (level : Nat) :
    (M).eval (d.motiveType F level) ρ = S.motiveDomain (d.signature M ρ) d.kind level := by
  change S.product (d.signature M ρ).indices _ = S.product (d.signature M ρ).indices _
  apply S.productExt
  intro i hi
  simp only [Model.eval, Model.evalWeak, extend, hf, modelApp]
  rw [TreeHierarchy.familyValue, S.beta hi]
  rfl

private theorem evalHypothesisBinder (d : InductiveDecl X) (ρ : X → V) (a g : V) (P : Term X) :
    (M).eval (d.hypothesisType P) (extend g (extend a ρ)) =
      S.hypothesisDomain (d.signature M ρ) ((M).eval P ρ) a g := by
  simp only [hypothesisType, TreeHierarchy.hypothesisDomain, TreeHierarchy.motiveAt, Model.eval,
    Model.evalWeak, Model.evalWeakThree, Model.evalWeakUnder]
  rfl

private theorem evalBranchBinder (d : InductiveDecl X) (ρ : X → V) {F C : Term X}
    (hf : (M).eval F ρ = S.familyValue (d.signature M ρ) d.kind)
    (hc : (M).eval C ρ = S.ctorValue (d.signature M ρ) d.kind)
    (w : S.TypedSignature (d.signature M ρ) d.shapeLevel) (P : Term X) :
    (M).eval (d.branchType F C P) ρ = S.branchDomain (d.signature M ρ) d.kind ((M).eval P ρ) := by
  change S.product (d.signature M ρ).shapes _ = S.product (d.signature M ρ).shapes _
  apply S.productExt
  intro a ha
  simp only [Model.eval, evalChildBinder S d ρ hf w ha]
  apply S.productExt
  intro g hg
  simp only [evalHypothesisBinder, Model.evalWeak, Model.evalWeakThree, TreeHierarchy.motiveAt, hc, modelApp,
    extend]
  rw [TreeHierarchy.ctorValue, S.beta ha, S.beta hg]
  rfl

private theorem evalRecResult (d : InductiveDecl X) (ρ : X → V) {F : Term X}
    (hf : (M).eval F ρ = S.familyValue (d.signature M ρ) d.kind) (P : Term X) :
    (M).eval (d.recResult F P) ρ =
      S.product (d.signature M ρ).indices (fun i => S.product (S.declFiber (d.signature M ρ) d.kind i)
        (fun x => S.motiveAt ((M).eval P ρ) i x)) := by
  change S.product (d.signature M ρ).indices _ = _
  apply S.productExt
  intro i hi
  simp only [Model.eval, Model.evalWeak, hf, extend, TreeHierarchy.motiveAt, modelApp]
  rw [TreeHierarchy.familyValue, S.beta hi]
  rfl

private theorem evalRecBinder (d : InductiveDecl X) (ρ : X → V) {F C : Term X}
    (hf : (M).eval F ρ = S.familyValue (d.signature M ρ) d.kind)
    (hc : (M).eval C ρ = S.ctorValue (d.signature M ρ) d.kind)
    (w : S.TypedSignature (d.signature M ρ) d.shapeLevel) (level : Nat) :
    (M).eval (d.recType F C level) ρ =
      S.product (S.motiveDomain (d.signature M ρ) d.kind level) (fun P =>
        S.product (S.branchDomain (d.signature M ρ) d.kind P) (fun _ =>
          S.product (d.signature M ρ).indices (fun i => S.product (S.declFiber (d.signature M ρ) d.kind i)
            (fun x => S.motiveAt P i x)))) := by
  rw [recType, Model.eval, evalMotiveBinder S d ρ hf]
  apply S.productExt
  intro P _
  rw [Model.eval]
  have hf' : (M).eval (F.ren some) (extend P ρ) =
      S.familyValue ((d.ren some).signature M (extend P ρ)) (d.ren some).kind := by
    rw [signatureWeak, Model.evalWeak, hf]
    rfl
  have hc' : (M).eval (C.ren some) (extend P ρ) =
      S.ctorValue ((d.ren some).signature M (extend P ρ)) (d.ren some).kind := by
    rw [signatureWeak, Model.evalWeak, hc]
    rfl
  have w' : S.TypedSignature ((d.ren some).signature M (extend P ρ)) (d.ren some).shapeLevel := by
    rwa [signatureWeak]
  rw [evalBranchBinder S (d.ren some) (extend P ρ) hf' hc' w', signatureWeak]
  apply S.productExt
  intro b _
  have hf'' : (M).eval ((F.ren some).ren some) (extend b (extend P ρ)) =
      S.familyValue (((d.ren some).ren some).signature M (extend b (extend P ρ)))
        ((d.ren some).ren some).kind := by
    rw [signatureWeak, Model.evalWeak]
    exact hf'
  rw [evalRecResult S _ _ hf'', signatureWeak, signatureWeak]
  rfl

-- The new constants are assigned their tree/model interpretations. Older
-- declarations keep their environment entries.
noncomputable def realize (d : InductiveDecl X) (ρ : X → V) (level : Nat) :
    Option (Option (Option X)) → V :=
  let σ := d.signature M ρ
  extend (S.recValue σ d.kind level)
    (extend (S.ctorValue σ d.kind) (extend (S.familyValue σ d.kind) ρ))

theorem realizeFits {d : InductiveDecl X} {Γ : Ctx X} {ρ : X → V} {level : Nat}
    (ok : d.Admissible Γ level) (fit : (M).Fits Γ ρ) :
    (M).Fits (d.recCtx Γ level) (d.realize S ρ level) := by
  let σ := d.signature M ρ
  let F := S.familyValue σ d.kind
  let C := S.ctorValue σ d.kind
  let ρF := extend F ρ
  let ρC := extend C ρF
  have w := ok.wf.typedSignature S fit
  have hf : S.mem F ((M).eval d.familyType ρ) := by
    rw [evalFamilyBinder]
    exact S.lamMem (fun i _ => S.fiberSort σ _ w ok.wf.size i)
  have hc : S.mem C ((M).eval d.ctorBinding ρF) := by
    have eq : (d.ren some).signature M ρF = σ := signatureWeak S _ _ _
    have w' : S.TypedSignature ((d.ren some).signature M ρF) d.shapeLevel := eq ▸ w
    have fv : (M).eval (.var none) ρF =
        S.familyValue ((d.ren some).signature M ρF) (d.ren some).kind := by
      rw [eq]
      rfl
    rw [ctorBinding, evalCtorBinder S _ _ fv w', eq]
    exact S.lamMem (fun _ ha => S.lamMem (fun _ hg => S.declNodeMem σ d.kind ha hg))
  have hr : S.mem (S.recValue σ d.kind level) ((M).eval (d.recBinding level) ρC) := by
    let d' := (d.ren some).ren some
    have eq : d'.signature M ρC = σ :=
      (signatureWeak S _ _ _).trans (signatureWeak S _ _ _)
    have w' : S.TypedSignature (d'.signature M ρC) d'.shapeLevel := eq ▸ w
    have fv : (M).eval (.var (some none)) ρC = S.familyValue (d'.signature M ρC) d'.kind := by
      rw [eq]
      rfl
    have cv : (M).eval (.var none) ρC = S.ctorValue (d'.signature M ρC) d'.kind := by
      rw [eq]
      rfl
    rw [recBinding, evalRecBinder S _ _ fv cv w', eq]
    exact S.lamMem (fun _ hP => S.lamMem (fun _ hb => S.lamMem (fun _ _ =>
      S.lamMem (fun _ hx => S.declRecMem σ d.kind w ok.eliminates hP hb hx))))
  exact (M).fitsBind ((M).fitsBind ((M).fitsBind fit hf) hc) hr

-- Every source typing derivation after the declaration preserves membership
-- in the old environment extended by the three constructed values.
theorem preservesTyping {d : InductiveDecl X} {Γ : Ctx X} {ρ : X → V} {level : Nat}
    (ok : d.Admissible Γ level) (fit : (M).Fits Γ ρ) (ht : Typing (d.recCtx Γ level) t a) :
    S.mem ((M).eval t (d.realize S ρ level)) ((M).eval a (d.realize S ρ level)) :=
  (M).sound ht _ (d.realizeFits S ok fit)

end InductiveDecl
end CCGo.Source
