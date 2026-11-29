import CCGo.Source.Preservation
import CCGo.Source.Sets

namespace CCGo.Source
open Term

-- σ contains exactly the preceding transparent definitions, fully expanded.
-- Checking a definition may unfold any of them inside its declared type.
inductive World : {X : Type} → Ctx X → (X → Term Empty) → Type 1 where
  | empty : World nil Empty.elim
  | define {Γ : Ctx X} {σ : X → Term Empty} (earlier : World Γ σ) (A value : Term X)
      (formation : Typing nil (A.sub σ) (.sort i)) (body : Typing nil (value.sub σ) (A.sub σ)) :
      World (bind Γ A) (extend (value.sub σ) σ)

namespace World

def close {σ : X → Term Empty} (_ : World Γ σ) := σ

theorem closeTyped (w : @World X Γ σ) (x : X) : Typing nil (σ x) ((Γ x).sub σ) := by
  induction w with
  | empty => exact nomatch x
  | @define X _ Γ σ earlier A value _ body ih =>
    have cancel (t : Term X) :
        (t.ren some).sub (extend (value.sub σ) σ) = t.sub σ := t.renSub some _ _ (fun _ => rfl)
    cases x with
    | none =>
      change Typing nil (value.sub σ) ((A.ren some).sub (extend (value.sub σ) σ))
      rwa [cancel]
    | some x =>
      change Typing nil (σ x) (((Γ x).ren some).sub (extend (value.sub σ) σ))
      rw [cancel]
      exact ih x

theorem eliminateDefinitions (w : World Γ σ) (h : Typing Γ t A) :
    Typing nil (t.sub σ) (A.sub σ) := Mode.substitution.typing h σ w.closeTyped

theorem eliminateConversions (w : World Γ σ) (e : Equal Γ t u A) :
    Equal nil (t.sub σ) (u.sub σ) (A.sub σ) := Mode.substitution.equality e σ w.closeTyped

def Checks {σ : X → Term Empty} (_ : World Γ σ) (t A : Term X) := Typing nil (t.sub σ) (A.sub σ)

def realize (M : Model V) (w : @World X Γ σ) (x : X) : V := M.eval (w.close x) Empty.elim

theorem realizeFits (M : Model V) (w : World Γ σ) : M.Fits Γ (w.realize M) := by
  intro x
  have hx := M.sound (w.closeTyped x) Empty.elim (fun x => nomatch x)
  exact M.evalSub (Γ x) σ Empty.elim (w.realize M) (fun _ => rfl) ▸ hx

theorem consistent (S : SetHierarchy V) (w : @World X Γ σ) (t : Term X) :
    ¬ w.Checks t (.pi (.sort 0) (.var none)) := fun h => S.consistent (t.sub σ) h

end World
end CCGo.Source
