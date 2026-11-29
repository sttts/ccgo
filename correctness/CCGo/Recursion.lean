import CCGo.Inductive

namespace CCGo.Inductive

universe i t p k m
variable {I : Sort i} (σ : Signature.{i,t,p,k} I)

-- A recursive field can have an index different from the enclosing node's.
abbrev Packed := (n : I) ×' Data σ n

def ChildOf (y : Packed σ) : Packed σ → Prop
  | ⟨_, .node c a children⟩ => ∃ j : σ.Child c a, y = ⟨σ.childIndex c a j, children j⟩

theorem childrenWellFounded : WellFounded (ChildOf σ) := by
  constructor
  intro ⟨i, x⟩
  induction x with
  | node c a children ih =>
    constructor
    intro y child
    obtain ⟨j, rfl⟩ := child
    exact ih j

-- A recursive call may cross one or more stored edges. The caller supplies
-- the descent evidence for each call, including calls under other binders.
abbrev Below := Relation.TransGen (ChildOf σ)

theorem belowWellFounded : WellFounded (Below σ) := (childrenWellFounded σ).transGen

noncomputable def structural (M : Packed σ → Sort m)
    (body : ∀ x, (∀ y, Below σ y x → M y) → M x) (x : Packed σ) : M x :=
  (belowWellFounded σ).fix body x

theorem noSelfCall (x : Packed σ) : ¬ Below σ x x := by
  induction x using (belowWellFounded σ).induction with
  | h x ih => exact fun loop => ih x loop loop

end CCGo.Inductive
