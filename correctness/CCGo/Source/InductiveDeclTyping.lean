import CCGo.Source.InductiveDecl
import CCGo.Source.Preservation

namespace CCGo.Source
namespace InductiveDecl
open Term

-- Moving the old scope cannot add references to the declared family.
private theorem renUnder (a : Term X) (r : X → Y) :
    (a.ren some).ren (Option.map r) = (a.ren r).ren some :=
  (a.renRen some (Option.map r) (fun x => some (r x)) (fun _ => rfl)).trans
    (a.renRen _ _ _ (fun _ => rfl)).symm

theorem WF.rename {d : InductiveDecl X} {Γ : Ctx X} {Δ : Ctx Y}
    (wf : d.WF Γ) (r : X → Y) (h : ∀ x, Δ (r x) = (Γ x).ren r) : (d.ren r).WF Δ := by
  have hShape := Mode.renameRules.under (s := ⟨r⟩) h d.shapes
  have hPos := Mode.renameRules.under hShape d.positions
  refine ⟨wf.size, wf.shapesSmall, wf.positionsSmall, ?_, ?_, ?_, ?_, ?_⟩
  · exact Mode.renameRules.typing wf.indices ⟨r⟩ h
  · exact Mode.renameRules.typing wf.shapes ⟨r⟩ h
  · exact Mode.renameRules.typing wf.positions ⟨Option.map r⟩ hShape
  · have hr := Mode.renameRules.typing wf.result ⟨Option.map r⟩ hShape
    change Typing _ _ ((d.indices.ren some).ren (Option.map r)) at hr
    rw [renUnder] at hr
    exact hr
  · have hn := Mode.renameRules.typing wf.next ⟨Option.map (Option.map r)⟩ hPos
    change Typing _ _ (((d.indices.ren some).ren some).ren (Option.map (Option.map r))) at hn
    rw [renUnder, renUnder] at hn
    exact hn

theorem WF.weaken {d : InductiveDecl X} {Γ : Ctx X} (wf : d.WF Γ) (a : Term X) :
    (d.ren some).WF (bind Γ a) :=
  wf.rename some (fun _ => rfl)

theorem WF.familyTyped {d : InductiveDecl X} (wf : d.WF Γ) :
    Typing Γ d.familyType (.sort (piLevel d.indexLevel (d.kind.level + 1))) :=
  .pi wf.indices (.sort _)

private theorem WF.childTyped {d : InductiveDecl X} {F : Term X} (wf : d.WF Γ)
    (hf : Typing Γ F d.familyType) :
    Typing (bind Γ d.shapes) (d.childType F)
      (.sort (piLevel d.positionSort d.kind.level)) :=
  .pi wf.positions (.app (Mode.weaken (Mode.weaken hf _) _) wf.next)

theorem WF.ctorTyped {d : InductiveDecl X} {F : Term X} (wf : d.WF Γ)
    (hf : Typing Γ F d.familyType) :
    Typing Γ (d.ctorType F)
      (.sort (piLevel d.shapeSort (piLevel (piLevel d.positionSort d.kind.level) d.kind.level))) :=
  .pi wf.shapes (.pi (wf.childTyped hf)
    (.app (Mode.weaken (Mode.weaken hf _) _) (Mode.weaken wf.result _)))

theorem WF.motiveTyped {d : InductiveDecl X} {F : Term X} (wf : d.WF Γ)
    (hf : Typing Γ F d.familyType) (level : Nat) :
    Typing Γ (d.motiveType F level)
      (.sort (piLevel d.indexLevel (piLevel d.kind.level (level + 1)))) :=
  .pi wf.indices (.pi (.app (Mode.weaken hf _) (.var none)) (.sort _))

private theorem renInst (t : Term X) (x : Term X) : (t.ren some).inst x = t :=
  (t.renSub some _ .var (fun _ => rfl)).trans (t.subVar _ (fun _ => rfl))

private theorem motiveTypeRen (d : InductiveDecl X) (F : Term X) (r : X → Y) (k : Nat) :
    (d.motiveType F k).ren r = (d.ren r).motiveType (F.ren r) k := by
  change Term.pi (d.indices.ren r)
    (.pi (.app ((F.ren some).ren (Option.map r)) (.var none)) (.sort k)) = _
  rw [renUnder]
  rfl

private theorem applyMotive (hp : Typing Γ P (.pi I (.pi (.app (F.ren some) (.var none)) (.sort k))))
    (hi : Typing Γ i I) (hx : Typing Γ x (.app F i)) :
    Typing Γ (.app (.app P i) x) (.sort k) := by
  have h := Typing.app hp hi
  change Typing Γ (.app P i) (.pi (.app ((F.ren some).inst i) i) (.sort k)) at h
  rw [renInst] at h
  exact .app h hx

private theorem instVarAfterRename (t : Term (Option X)) (r : X → Y) (x : Y) :
    (t.ren (Option.map r)).inst (.var x) = t.ren (extend x r) := by
  have e : (t.sub var).ren (extend x r) = t.sub (fun i => .var (extend x r i)) :=
    t.subRen _ _ _ (fun _ => rfl)
  rw [t.subVar _ (fun _ => rfl)] at e
  exact (t.renSub _ _ _ (Option.rec rfl (fun _ => rfl))).trans e.symm

private theorem renCongr (t : Term X) (f g : X → Y) (h : ∀ x, f x = g x) :
    t.ren f = t.ren g := by
  have e := (t.subRen var f (fun x => .var (g x)) (fun x => congrArg var (h x))).trans
    (t.subRen var g _ (fun _ => rfl)).symm
  rw [t.subVar var (fun _ => rfl)] at e
  exact e

private theorem renThree (t : Term X) :
    ((t.ren some).ren some).ren some = t.ren (fun x => some (some (some x))) :=
  ((t.ren some).renRen some some _ (fun _ => rfl)).trans (t.renRen some _ _ (fun _ => rfl))

private theorem weakenThree (ht : Typing Γ t T) (a b c) :
    Typing (bind (bind (bind Γ a) b) c)
      (t.ren (fun x => some (some (some x)))) (T.ren (fun x => some (some (some x)))) := by
  have h := Mode.weaken (Mode.weaken (Mode.weaken ht a) b) c
  rw [renThree, renThree] at h
  exact h

private theorem WF.hypothesisTyped {d : InductiveDecl X} {F P : Term X} (wf : d.WF Γ)
    (hp : Typing Γ P (d.motiveType F k)) :
    Typing (bind (bind Γ d.shapes) (d.childType F)) (d.hypothesisType P)
      (.sort (piLevel d.positionSort k)) := by
  apply Typing.pi (Mode.weaken wf.positions _)
  let ΓA := bind Γ d.shapes
  let ΓG := bind ΓA (d.childType F)
  let ΓJ := bind ΓG (d.positions.ren some)
  let old := fun x : X => some (some (some x))
  have hp' : Typing ΓJ (P.ren old) ((d.motiveType F k).ren old) :=
    weakenThree hp _ _ _
  rw [motiveTypeRen] at hp'
  have shift := Mode.renameRules.under (Γ := ΓA) (Δ := ΓG) (s := ⟨some⟩) (fun _ => rfl) d.positions
  have hi := Mode.renameRules.typing wf.next ⟨Option.map some⟩ shift
  change Typing ΓJ (d.next.ren (Option.map some)) (((d.indices.ren some).ren some).ren (Option.map some)) at hi
  rw [renUnder, renThree] at hi
  let body := Term.app ((F.ren some).ren some) d.next
  have g : Typing ΓJ (.var (some none)) (.pi ((d.positions.ren some).ren some)
      ((body.ren (Option.map some)).ren (Option.map some))) := .var (some none)
  have gx := Typing.app g (Typing.var none)
  change Typing ΓJ (.app (.var (some none)) (.var none))
    (((body.ren (Option.map some)).ren (Option.map some)).inst (.var none)) at gx
  rw [body.renRen (Option.map some) (Option.map some) (Option.map (fun z => some (some z)))
    (Option.rec rfl (fun _ => rfl)),
    instVarAfterRename] at gx
  let move := extend (none : Option (Option (Option X))) (fun z : Option X => some (some z))
  change Typing ΓJ _ (.app (((F.ren some).ren some).ren move) (d.next.ren move)) at gx
  rw [renCongr d.next move (Option.map some) (Option.rec rfl (fun _ => rfl))] at gx
  rw [((F.ren some).renRen some move (fun z => some (some z)) (fun _ => rfl)),
    F.renRen some (fun z => some (some z)) old (fun _ => rfl)] at gx
  exact applyMotive hp' hi gx

private theorem instantiateFresh (t : Term (Option X)) :
    (t.ren (Option.map some)).inst (.var none) = t := by
  rw [instVarAfterRename]
  have e := t.subRen var (extend none some) var
    (Option.rec rfl (fun _ => rfl))
  rw [t.subVar var (fun _ => rfl)] at e
  exact e

private theorem WF.branchTyped {d : InductiveDecl X} {F C P : Term X} (wf : d.WF Γ)
    (hf : Typing Γ F d.familyType) (hc : Typing Γ C (d.ctorType F))
    (hp : Typing Γ P (d.motiveType F k)) :
    ∃ s, Typing Γ (d.branchType F C P) (.sort s) := by
  refine ⟨_, .pi wf.shapes (.pi (wf.childTyped hf) (Typing.pi (j := k) (wf.hypothesisTyped hp) ?_))⟩
  let ΓA := bind Γ d.shapes
  let G := d.childType F
  let ΓG := bind ΓA G
  let H := d.hypothesisType P
  let ΓH := bind ΓG H
  let out := Term.app ((F.ren some).ren some) (d.result.ren some)
  let body := Term.pi G out
  have ca := Typing.app (Mode.weaken hc d.shapes) (Typing.var none)
  change Typing ΓA (.app (C.ren some) (.var none)) ((body.ren (Option.map some)).inst (.var none)) at ca
  rw [instantiateFresh] at ca
  have cag := Typing.app (Mode.weaken ca G) (Typing.var none)
  change Typing ΓG (.app (.app ((C.ren some).ren some) (.var (some none))) (.var none))
    ((out.ren (Option.map some)).inst (.var none)) at cag
  rw [instantiateFresh] at cag
  have x := Mode.weaken cag H
  change Typing ΓH (.app (.app (((C.ren some).ren some).ren some) (.var (some (some none)))) (.var (some none)))
    (.app (((F.ren some).ren some).ren some) ((d.result.ren some).ren some)) at x
  rw [renThree, renThree] at x
  have p := weakenThree hp d.shapes G H
  rw [motiveTypeRen] at p
  have i := Mode.weaken (Mode.weaken wf.result G) H
  rw [renThree] at i
  exact applyMotive p i x

private theorem WF.recResultTyped {d : InductiveDecl X} {F P : Term X} (wf : d.WF Γ)
    (hf : Typing Γ F d.familyType) (hp : Typing Γ P (d.motiveType F k)) :
    ∃ s, Typing Γ (d.recResult F P) (.sort s) := by
  let a := Term.app (F.ren some) (.var none)
  let ΓIX := bind (bind Γ d.indices) a
  refine ⟨_, .pi wf.indices (Typing.pi (j := k) (.app (Mode.weaken hf _) (.var none)) ?_)⟩
  have p := Mode.weaken (Mode.weaken hp d.indices) a
  rw [motiveTypeRen, motiveTypeRen] at p
  exact applyMotive p (Typing.var (Γ := ΓIX) (some none)) (Typing.var none)

private theorem ctorTypeRen (d : InductiveDecl X) (F : Term X) (r : X → Y) :
    (d.ctorType F).ren r = (d.ren r).ctorType (F.ren r) := by
  dsimp only [ctorType, childType, ren, Term.ren]
  rw [renUnder, renUnder, renUnder]

theorem WF.recTyped {d : InductiveDecl X} {F C : Term X} (wf : d.WF Γ)
    (hf : Typing Γ F d.familyType) (hc : Typing Γ C (d.ctorType F)) (k : Nat) :
    ∃ s, Typing Γ (d.recType F C k) (.sort s) := by
  let M := d.motiveType F k
  let ΓP := bind Γ M
  let d' := d.ren some
  let F' := F.ren some
  let C' := C.ren some
  have wf' : d'.WF ΓP := wf.weaken M
  have hf' : Typing ΓP F' d'.familyType := Mode.weaken hf M
  have hc' : Typing ΓP C' (d'.ctorType F') := by
    rw [← ctorTypeRen]
    exact Mode.weaken hc M
  have hp' : Typing ΓP (.var none) (d'.motiveType F' k) := by
    rw [← motiveTypeRen]
    exact .var none
  obtain ⟨_, hBranch⟩ := wf'.branchTyped hf' hc' hp'
  let B := d'.branchType F' C' (.var none)
  obtain ⟨_, hResult⟩ := (wf'.weaken B).recResultTyped (Mode.weaken hf' B) (by
    rw [← motiveTypeRen]
    exact Mode.weaken hp' B)
  exact ⟨_, .pi (wf.motiveTyped hf k) (.pi hBranch hResult)⟩

-- The three generated types themselves are derivable in their preceding
-- contexts, independently of the semantic realization.
theorem WF.bindingsTyped {d : InductiveDecl X} (wf : d.WF Γ) (k : Nat) :
    (∃ s, Typing Γ d.familyType (.sort s)) ∧
    (∃ s, Typing (d.familyCtx Γ) d.ctorBinding (.sort s)) ∧
    (∃ s, Typing (d.ctorCtx Γ) (d.recBinding k) (.sort s)) := by
  have wfF : (d.ren some).WF (d.familyCtx Γ) := wf.weaken _
  have hF : Typing (d.familyCtx Γ) (.var none) (d.ren some).familyType := .var none
  refine ⟨⟨_, wf.familyTyped⟩, ⟨_, wfF.ctorTyped hF⟩, ?_⟩
  apply (wfF.weaken _).recTyped (Mode.weaken hF _)
  rw [← ctorTypeRen]
  exact .var none

end InductiveDecl
end CCGo.Source
