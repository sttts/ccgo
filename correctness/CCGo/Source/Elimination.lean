import CCGo.Source.InductiveSets

namespace CCGo.Source
namespace SetHierarchy
variable {V : Type u} (S : SetHierarchy V)

theorem eta {a b g} (hg : S.mem g (S.product a b)) :
    S.trace a (S.applyGraph g) = g := by
  apply S.ext
  intro p
  constructor
  · intro h
    obtain ⟨x, _, z, hz, rfl⟩ := S.memTrace.mp h
    exact S.memApply.mp hz
  · intro hp
    have h := S.memPower.mp (S.memSep.mp hg).1 p hp
    obtain ⟨x, hx, z, _, rfl⟩ := S.memTrace.mp h
    exact S.memTrace.mpr ⟨x, hx, z, S.memApply.mpr hp, rfl⟩

end SetHierarchy

structure SignatureValue (V : Type u) where
  indices : V
  shapes : V
  children : V → V
  result : V → V
  next : V → V → V

namespace TreeHierarchy
variable {V : Type u} (S : TreeHierarchy V) (d : SignatureValue V)

abbrev W := S.Tree d.shapes d.children
noncomputable abbrev Fiber := S.family d.shapes d.children d.result d.next
abbrev Good (t : S.W d) := t.Valid d.result d.next

noncomputable def recover {i x} (h : S.mem x (S.Fiber d i)) : S.W d :=
  (S.member.mp h).choose

theorem recovered {i x} (h : S.mem x (S.Fiber d i)) :
    S.Good d (S.recover d h) ∧ d.result (S.recover d h).root = i ∧ x = S.code (S.recover d h) :=
  (S.member.mp h).choose_spec

noncomputable def tabulate {a : V} (f : S.Member a → V) : V := open Classical in
  S.trace a (fun x => if h : S.mem x a then f ⟨x,h⟩ else S.zero)

theorem atPosition (f : S.Member a → V) (j : S.Member a) : S.applyGraph (S.tabulate f) j = f j := by
  classical
  simp only [tabulate, S.beta j.property, dif_pos j.property]

theorem tabulateMem {a b} (f : S.Member a → V) (h : ∀ j, S.mem (f j) (b j)) :
    S.mem (S.tabulate f) (S.product a b) := by
  classical
  exact S.lamMem (fun x hx => by simpa only [dif_pos hx] using h ⟨x,hx⟩)

def Args (a g : V) := S.mem a d.shapes ∧ S.mem g (S.product (d.children a) (fun j => S.Fiber d (d.next a j)))

theorem childMem {a g} (h : S.Args d a g) (j : S.Member (d.children a)) :
    S.mem (S.applyGraph g j) (S.Fiber d (d.next a j)) := (S.memSep.mp h.2).2 _ j.property

noncomputable def makeTree {a g} (h : S.Args d a g) : S.W d :=
  .node ⟨a,h.1⟩ (fun j => S.recover d (S.childMem d h j))

theorem madeGood {a g} (h : S.Args d a g) : S.Good d (S.makeTree d h) := fun j =>
  let recov := S.recovered d (S.childMem d h j)
  ⟨recov.2.1, recov.1⟩

noncomputable def node (a g : V) : V := open Classical in
  if h : S.Args d a g then S.code (S.makeTree d h) else S.zero

theorem nodeMem {a g} (h : S.Args d a g) : S.mem (S.node d a g) (S.Fiber d (d.result a)) :=
  S.member.mpr ⟨S.makeTree d h, S.madeGood d h, rfl, dif_pos h⟩

noncomputable def fold (branch : V → V → V → V) : S.W d → V
  | .node a kids =>
    branch a (S.tabulate (fun j => S.code (kids j))) (S.tabulate (fun j => fold branch (kids j)))

noncomputable def recVal (branch : V → V → V → V) (i x : V) : V := open Classical in
  if h : S.mem x (S.Fiber d i) then S.fold d branch (S.recover d h) else S.zero

theorem nodeChildren {a g} (h : S.Args d a g) :
    S.tabulate (fun j => S.code (S.recover d (S.childMem d h j))) = g := by
  classical
  apply Eq.trans _ (S.eta h.2)
  apply S.traceExt
  intro j hj
  simp only [dif_pos hj]
  exact (S.recovered d (S.childMem d h ⟨j,hj⟩)).2.2.symm

theorem iota {a g} (h : S.Args d a g) (branch : V → V → V → V) :
    S.recVal d branch (d.result a) (S.node d a g) = branch a g
      (S.tabulate (fun j : S.Member (d.children a) => S.recVal d branch (d.next a j) (S.applyGraph g j))) := by
  classical
  have mem := S.nodeMem d h
  have eq : S.recover d mem = S.makeTree d h := by
    apply S.codeInj
    exact (S.recovered d mem).2.2.symm.trans (dif_pos h)
  simp only [recVal, dif_pos mem, eq, makeTree, fold, S.nodeChildren d h]
  congr 1
  apply S.traceExt
  intro j hj
  simp only [dif_pos hj, dif_pos (S.childMem d h ⟨j,hj⟩)]

-- R is the dependent motive, valued in sets; b supplies the constructor
-- branch. Its induction hypotheses are exactly the results for stored children.
def BranchOK (R : V → V → V) (b : V → V → V → V) := ∀ a g ih, S.Args d a g →
  S.mem ih (S.product (d.children a) (fun j => R (d.next a j) (S.applyGraph g j))) →
  S.mem (b a g ih) (R (d.result a) (S.node d a g))

theorem foldMem {R b} (hb : S.BranchOK d R b) (t : S.W d) (ht : S.Good d t) :
    S.mem (S.fold d b t) (R (d.result t.root) (S.code t)) := by
  classical
  induction t with
  | node a kids ih =>
    let g := S.tabulate (fun j => S.code (kids j))
    have args : S.Args d a g := ⟨a.property, S.tabulateMem _ (fun j =>
      S.member.mpr ⟨kids j, (ht j).2, (ht j).1, rfl⟩)⟩
    have eq : S.makeTree d args = Tree.node a kids := by
      unfold makeTree
      congr 1
      funext j
      apply S.codeInj
      exact (S.recovered d (S.childMem d args j)).2.2.symm.trans (S.atPosition _ j)
    have nodeEq : S.node d a g = S.code (.node a kids) :=
      (dif_pos args).trans (congrArg S.code eq)
    rw [← nodeEq]
    apply hb _ _ _ args
    apply S.tabulateMem
    intro j
    rw [S.atPosition, ← (ht j).1]
    exact ih j (ht j).2

theorem recMem {i x R b} (hx : S.mem x (S.Fiber d i)) (hb : S.BranchOK d R b) :
    S.mem (S.recVal d b i x) (R i x) := by
  classical
  obtain ⟨valid, index, code⟩ := S.recovered d hx
  rw [recVal, dif_pos hx]
  simpa only [index, ← code] using S.foldMem d hb _ valid

end TreeHierarchy
end CCGo.Source
