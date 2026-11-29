import CCGo.Source.InductiveDeclCases

namespace CCGo.Source
open Term

-- Expand earlier definitions in the signature, lifting past each local field.
def InductiveDecl.expand (d : InductiveDecl X) (σ : X → Term Y) : InductiveDecl Y :=
  { d with
    indices := d.indices.sub σ
    shapes := d.shapes.sub σ
    positions := d.positions.sub (liftSub σ)
    result := d.result.sub (liftSub σ)
    next := d.next.sub (liftSub (liftSub σ)) }

-- X contains all names, Y only the generated constants. σ expands a source
-- name to a term over Y. The declared types of those constants form Γ.
inductive Declarations : {X Y : Type} → Ctx Y → (X → Term Y) → Prop where
  | empty : Declarations nil (Empty.elim : Empty → Term Empty)
  | define {Γ : Ctx Y} {σ : X → Term Y} (prior : Declarations Γ σ) (a v : Term X)
      (formation : Typing Γ (a.sub σ) (.sort i)) (body : Typing Γ (v.sub σ) (a.sub σ)) :
      Declarations Γ (extend (v.sub σ) σ)
  | family {Γ : Ctx Y} {σ : X → Term Y} (prior : Declarations Γ σ) (d : InductiveDecl X)
      (level : Nat) (ok : (d.expand σ).Admissible Γ level) :
      Declarations ((d.expand σ).recCtx Γ level) (liftSub (liftSub (liftSub σ)))

namespace Declarations

def Checks {σ : X → Term Y} (_ : Declarations Γ σ) (t a : Term X) :=
  Typing Γ (t.sub σ) (a.sub σ)

-- Transparent definitions expand in place. Only a family extends the model
-- environment, with its generated family, constructor and recursor values.
theorem hasEnvironment (S : TreeHierarchy V) (ds : Declarations Γ σ) :
    ∃ ρ, S.toSetHierarchy.model.Fits Γ ρ := by
  induction ds with
  | empty => exact ⟨Empty.elim, fun x => nomatch x⟩
  | define _ _ _ _ _ ih => exact ih
  | family prior d level ok ih =>
    obtain ⟨ρ, h⟩ := ih
    exact ⟨_, InductiveDecl.realizeFits S ok h⟩

-- A single valuation of the original source names validates every judgment
-- checked after expansion, including uses of definitions under binders.
theorem sound (S : TreeHierarchy V) (ds : @Declarations X Y Γ σ) :
    ∃ τ : X → V, ∀ {t a}, ds.Checks t a →
      S.mem (S.toSetHierarchy.model.eval t τ) (S.toSetHierarchy.model.eval a τ) := by
  let M := S.toSetHierarchy.model
  obtain ⟨ρ, h⟩ := ds.hasEnvironment S
  let τ := fun x => M.eval (σ x) ρ
  refine ⟨τ, fun {t a} ht => ?_⟩
  have eq (v : Term X) := M.evalSub v σ ρ τ (fun _ => rfl)
  rw [← eq t, ← eq a]
  exact M.sound ht ρ h

theorem consistent (S : TreeHierarchy V) (ds : @Declarations X Y Γ σ) (t : Term X) :
    ¬ ds.Checks t falseType := by
  obtain ⟨τ, h⟩ := ds.sound S
  exact fun ht => S.toSetHierarchy.model.noFalseMember τ _ (h ht)

end Declarations
end CCGo.Source
