import CCGo.Source.Elimination

namespace CCGo.Source
namespace TreeHierarchy
variable {V : Type u} (S : TreeHierarchy V) (d : SignatureValue V)

def InhabitedAt (i : V) := ∃ t : S.W d, S.Good d t ∧ d.result t.root = i

def evidence (i : V) : V := S.sep (S.singleton S.zero) (fun _ => S.InhabitedAt d i)

theorem evidenceProp (i : V) : S.mem (S.evidence d i) S.propSort :=
  S.memPower.mpr (fun _ h => (S.memSep.mp h).1)

theorem witness {i} (h : S.InhabitedAt d i) : S.mem S.zero (S.evidence d i) :=
  S.memSep.mpr ⟨S.memSingle.mpr rfl, h⟩

theorem introEvidence {a g} (ha : S.mem a d.shapes)
    (hg : S.mem g (S.product (d.children a) (fun j => S.evidence d (d.next a j)))) :
    S.mem S.zero (S.evidence d (d.result a)) := by
  have h (j : S.Member (d.children a)) : S.InhabitedAt d (d.next a j) :=
    (S.memSep.mp ((S.memSep.mp hg).2 j.val j.property)).2
  exact S.witness d ⟨.node ⟨a,ha⟩ (fun j => (h j).choose),
    fun j => ⟨(h j).choose_spec.2, (h j).choose_spec.1⟩, rfl⟩

-- All proofs denote zero. A propositional motive can be carried by induction
-- on a witnessing tree, independently of which tree witnesses the evidence.
theorem elimEvidence {R : V → V → V}
    (step : ∀ a, S.mem a d.shapes →
      (∀ j, S.mem j (d.children a) → S.InhabitedAt d (d.next a j)) →
      (∀ j, S.mem j (d.children a) → S.mem S.zero (R (d.next a j) S.zero)) →
      S.mem S.zero (R (d.result a) S.zero))
    {i p} (hp : S.mem p (S.evidence d i)) : S.mem S.zero (R i p) := by
  obtain ⟨hz, t, good, rfl⟩ := S.memSep.mp hp
  rw [S.memSingle.mp hz]
  clear hp hz
  induction t with
  | node a kids ih =>
    apply step a a.property
    · intro j hj
      exact ⟨kids ⟨j,hj⟩, (good ⟨j,hj⟩).2, (good ⟨j,hj⟩).1⟩
    · intro j hj
      exact (good ⟨j,hj⟩).1 ▸ ih ⟨j,hj⟩ (good ⟨j,hj⟩).2

theorem excluded {i} (h : ∀ a, S.mem a d.shapes → d.result a ≠ i) :
    ¬ S.InhabitedAt d i := by
  rintro ⟨t, _, hi⟩
  cases t with
  | node a _ => exact h a a.property hi

end TreeHierarchy
end CCGo.Source
