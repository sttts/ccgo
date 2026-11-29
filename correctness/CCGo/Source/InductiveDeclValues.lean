import CCGo.Source.InductiveDecl

namespace CCGo.Source
namespace TreeHierarchy

variable {V : Type u} (S : TreeHierarchy V) (d : SignatureValue V) (k : FamilyKind)

-- The source rules prove these conditions for the interpreted signature.
structure TypedSignature (level : Nat) : Prop where
  shapes : S.mem d.shapes (S.U level)
  children : ∀ a, S.mem a d.shapes → S.mem (d.children a) (S.U level)
  result : ∀ a, S.mem a d.shapes → S.mem (d.result a) d.indices
  next : ∀ a, S.mem a d.shapes → ∀ j, S.mem j (d.children a) → S.mem (d.next a j) d.indices

noncomputable def declFiber (i : V) : V :=
  match k with
  | .data _ => S.Fiber d i
  | .prop => S.evidence d i

noncomputable def childDomain (a : V) : V :=
  S.product (d.children a) (fun j => S.declFiber d k (d.next a j))

noncomputable def declNode (a g : V) : V :=
  match k with
  | .data _ => S.node d a g
  | .prop => S.zero

noncomputable def motiveAt (P i x : V) : V :=
  S.applyGraph (S.applyGraph P i) x

noncomputable def motiveDomain (level : Nat) : V :=
  S.product d.indices (fun i => S.product (S.declFiber d k i) (fun _ => S.sort level))

noncomputable def hypothesisDomain (P a g : V) : V :=
  S.product (d.children a) (fun j => S.motiveAt P (d.next a j) (S.applyGraph g j))

noncomputable def branchDomain (P : V) : V :=
  S.product d.shapes (fun a => S.product (S.childDomain d k a) (fun g =>
    S.product (S.hypothesisDomain d P a g) (fun _ => S.motiveAt P (d.result a) (S.declNode d k a g))))

noncomputable def applyBranch (b a g ih : V) : V :=
  S.applyGraph (S.applyGraph (S.applyGraph b a) g) ih

theorem fiberSort (small : S.TypedSignature d level)
    (same : ∀ j, k = .data j → level = j) (i : V) :
    S.mem (S.declFiber d k i) (S.sort k.level) := by
  cases k with
  | data j =>
    cases same j rfl
    exact S.familySmall small.shapes small.children d.result d.next i
  | prop => exact S.evidenceProp d i

theorem declNodeMem {a g} (ha : S.mem a d.shapes) (hg : S.mem g (S.childDomain d k a)) :
    S.mem (S.declNode d k a g) (S.declFiber d k (d.result a)) := by
  cases k with
  | data => exact S.nodeMem d ⟨ha, hg⟩
  | prop => exact S.introEvidence d ha hg

theorem motiveAtSort {P i x m} (hP : S.mem P (S.motiveDomain d k m))
    (hi : S.mem i d.indices) (hx : S.mem x (S.declFiber d k i)) :
    S.mem (S.motiveAt P i x) (S.sort m) :=
  S.model.appMem (S.model.appMem hP hi) hx

theorem branchMem {P b a g ih} (hb : S.mem b (S.branchDomain d k P))
    (ha : S.mem a d.shapes) (hg : S.mem g (S.childDomain d k a))
    (hih : S.mem ih (S.hypothesisDomain d P a g)) :
    S.mem (S.applyBranch b a g ih) (S.motiveAt P (d.result a) (S.declNode d k a g)) :=
  S.model.appMem (S.model.appMem (S.model.appMem hb ha) hg) hih

noncomputable def declRec (b i x : V) : V :=
  match k with
  | .data _ => S.recVal d (S.applyBranch b) i x
  | .prop => S.zero

theorem declRecMem (hD : S.TypedSignature d level) (allowed : k.Eliminates m)
    {P b i x} (hP : S.mem P (S.motiveDomain d k m)) (hb : S.mem b (S.branchDomain d k P))
    (hx : S.mem x (S.declFiber d k i)) :
    S.mem (S.declRec d k b i x) (S.motiveAt P i x) := by
  cases k with
  | data =>
    apply S.recMem d hx
    intro a g ih h hih
    exact S.branchMem d _ hb h.1 h.2 hih
  | prop =>
    have hm : m = 0 := allowed
    subst m
    apply S.elimEvidence d _ hx
    intro a ha hKids hIH
    let g := S.tabulate (fun _ : S.Member (d.children a) => S.zero)
    have hg : S.mem g (S.childDomain d .prop a) :=
      S.tabulateMem _ (fun j => S.witness d (hKids j j.property))
    have hih : S.mem g (S.hypothesisDomain d P a g) := by
      apply S.tabulateMem
      intro j
      rw [S.atPosition]
      exact hIH j j.property
    have h := S.branchMem d .prop hb ha hg hih
    have hsort := S.motiveAtSort d .prop hP (hD.result a ha) (S.introEvidence d ha hg)
    have eq := S.proofZero hsort h
    exact Eq.subst (motive := fun v => S.mem v (S.motiveAt P (d.result a) S.zero)) eq h

-- Data computes by W-tree induction. For a Prop motive both sides denote
-- the unique proof of the same proposition.
theorem declIota (w : S.TypedSignature d level) (allowed : k.Eliminates m)
    {P b a g} (hP : S.mem P (S.motiveDomain d k m)) (hb : S.mem b (S.branchDomain d k P))
    (ha : S.mem a d.shapes) (hg : S.mem g (S.childDomain d k a)) :
    S.declRec d k b (d.result a) (S.declNode d k a g) = S.applyBranch b a g
      (S.tabulate (fun j : S.Member (d.children a) => S.declRec d k b (d.next a j) (S.applyGraph g j))) := by
  cases k with
  | data => exact S.iota d ⟨ha, hg⟩ _
  | prop =>
    have hm : m = 0 := allowed
    subst m
    let f := fun j : S.Member (d.children a) => S.declRec d .prop b (d.next a j) (S.applyGraph g j)
    have ih : S.mem (S.tabulate f) (S.hypothesisDomain d P a g) :=
      S.tabulateMem f (fun j => S.declRecMem d .prop w rfl hP hb (S.model.appMem hg j.property))
    have output := S.branchMem d .prop hb ha hg ih
    have hsort := S.motiveAtSort d .prop hP (w.result a ha) (S.declNodeMem d .prop ha hg)
    exact (S.proofZero hsort output).symm

noncomputable def familyValue : V := S.trace d.indices (S.declFiber d k)

noncomputable def ctorValue : V :=
  S.trace d.shapes (fun a => S.trace (S.childDomain d k a) (S.declNode d k a))

noncomputable def recValue (level : Nat) : V :=
  S.trace (S.motiveDomain d k level) (fun P => S.trace (S.branchDomain d k P)
    (fun b => S.trace d.indices (fun i => S.trace (S.declFiber d k i) (S.declRec d k b i))))

end TreeHierarchy
end CCGo.Source
