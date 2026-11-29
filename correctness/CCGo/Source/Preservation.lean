import CCGo.Source.Substitution

namespace CCGo.Source
open Term

-- Renaming and substitution have the same traversal of a typing derivation.
-- They differ at variables and in the evidence carried under a binder.
inductive Mode where | rename | substitute

namespace Mode

def Map : Mode → Type → Type → Type 1
  | .rename, X, Y => ULift (X → Y)
  | .substitute, X, Y => X → Term Y

def act (k : Mode) (s : k.Map X Y) (t : Term X) : Term Y :=
  match k with
  | .rename => t.ren s.down
  | .substitute => t.sub s

def lift (k : Mode) (s : k.Map X Y) : k.Map (Option X) (Option Y) :=
  match k with
  | .rename => ⟨Option.map s.down⟩
  | .substitute => liftSub s

variable (k : Mode) (s : k.Map X Y)

theorem mapSort (i : Nat) : k.act s (.sort i) = .sort i := by cases k <;> rfl
theorem mapPi (a b) : k.act s (.pi a b) = .pi (k.act s a) (k.act (k.lift s) b) := by cases k <;> rfl
theorem mapLam (a t) : k.act s (.lam a t) = .lam (k.act s a) (k.act (k.lift s) t) := by cases k <;> rfl
theorem mapApp (f x) : k.act s (.app f x) = .app (k.act s f) (k.act s x) := by cases k <;> rfl
theorem mapLet (a x t) :
    k.act s (.letE a x t) = .letE (k.act s a) (k.act s x) (k.act (k.lift s) t) := by cases k <;> rfl
theorem mapInst (b x) : k.act s (b.inst x) = (k.act (k.lift s) b).inst (k.act s x) := by
  cases k with
  | rename => exact b.instRen _ _
  | substitute => exact b.instSub _ _

structure Discipline (k : Mode) where
  Rel : {X Y : Type} → Ctx X → Ctx Y → k.Map X Y → Prop
  atVar : ∀ {X Y : Type} {Γ : Ctx X} {Δ : Ctx Y} {s}, Rel Γ Δ s →
    ∀ x, Typing Δ (k.act s (.var x)) (k.act s (Γ x))
  under : ∀ {X Y : Type} {Γ : Ctx X} {Δ : Ctx Y} {s}, Rel Γ Δ s →
    ∀ a, Rel (bind Γ a) (bind Δ (k.act s a)) (k.lift s)

namespace Discipline

variable {k : Mode} (D : Discipline k)

mutual
  theorem typing {X Y : Type} {Γ : Ctx X} {Δ : Ctx Y} {t a : Term X} (d : Typing Γ t a) (s : k.Map X Y) (h : D.Rel Γ Δ s) :
      Typing Δ (k.act s t) (k.act s a) := by
    match d with
    | .var x => exact D.atVar h x
    | .sort i => simpa only [mapSort] using Typing.sort (Γ := Δ) i
    | .pi ha hb =>
      simp only [mapPi, mapSort]
      apply Typing.pi (i := _) (j := _)
      · simpa only [mapSort] using typing ha s h
      · simpa only [mapSort] using typing hb (k.lift s) (D.under h _)
    | .lam ha hb ht =>
      simp only [mapLam, mapPi]
      exact .lam (by simpa only [mapSort] using typing ha s h)
        (by simpa only [mapSort] using typing hb (k.lift s) (D.under h _)) (typing ht (k.lift s) (D.under h _))
    | .app hf hx =>
      simp only [mapApp, mapInst]
      exact .app (by simpa only [mapPi] using typing hf s h) (typing hx s h)
    | .letE ha hx ht =>
      simp only [mapLet, mapInst]
      exact .letE (by simpa only [mapSort] using typing ha s h) (typing hx s h) (typing ht (k.lift s) (D.under h _))
    | .conv ht e => exact .conv (typing ht s h) (by simpa only [mapSort] using equality e s h)
  termination_by structural d

  theorem equality {X Y : Type} {Γ : Ctx X} {Δ : Ctx Y} {t u a : Term X} (d : Equal Γ t u a) (s : k.Map X Y) (h : D.Rel Γ Δ s) :
      Equal Δ (k.act s t) (k.act s u) (k.act s a) := by
    match d with
    | .refl ht => exact .refl (typing ht s h)
    | .sym e => exact .sym (equality e s h)
    | .trans e f => exact .trans (equality e s h) (equality f s h)
    | .conv e f => exact .conv (equality e s h) (by simpa only [mapSort] using equality f s h)
    | .beta ha ht hx =>
      simp only [mapApp, mapLam, mapInst]
      exact .beta (by simpa only [mapSort] using typing ha s h) (typing ht (k.lift s) (D.under h _)) (typing hx s h)
    | .zeta ha hx ht =>
      simp only [mapLet, mapInst]
      exact .zeta (by simpa only [mapSort] using typing ha s h) (typing hx s h) (typing ht (k.lift s) (D.under h _))
    | .pi ea eb =>
      simp only [mapPi, mapSort]
      exact .pi (by simpa only [mapSort] using equality ea s h)
        (by simpa only [mapSort] using equality eb (k.lift s) (D.under h _))
    | .lam ea hb et =>
      simp only [mapLam, mapPi]
      exact .lam (by simpa only [mapSort] using equality ea s h)
        (by simpa only [mapSort] using typing hb (k.lift s) (D.under h _)) (equality et (k.lift s) (D.under h _))
    | .app ef ex =>
      simp only [mapApp, mapInst]
      exact .app (by simpa only [mapPi] using equality ef s h) (equality ex s h)
    | .letE ea ex et =>
      simp only [mapLet, mapInst]
      exact .letE (by simpa only [mapSort] using equality ea s h) (equality ex s h) (equality et (k.lift s) (D.under h _))
    | .proof hp ht hu => exact .proof (by simpa only [mapSort] using typing hp s h) (typing ht s h) (typing hu s h)
  termination_by structural d
end

end Discipline

def renameRules : Discipline .rename where
  Rel Γ Δ r := ∀ x, Δ (r.down x) = (Γ x).ren r.down
  atVar := by
    intro X Y Γ Δ r h x
    change Typing Δ (.var (r.down x)) ((Γ x).ren r.down)
    rw [← h x]
    exact Typing.var _
  under := by
    intro X Y Γ Δ r h a i
    cases i with
    | none =>
      exact (a.renRen r.down some (fun z => some (r.down z)) (fun _ => rfl)).trans
        (a.renRen some (Option.map r.down) _ (fun _ => rfl)).symm
    | some x =>
      change (Δ (r.down x)).ren some = ((Γ x).ren some).ren (Option.map r.down)
      rw [h x]
      exact ((Γ x).renRen r.down some (fun z => some (r.down z)) (fun _ => rfl)).trans
        ((Γ x).renRen some (Option.map r.down) _ (fun _ => rfl)).symm

theorem weaken (d : Typing Γ t a) (b : Term X) : Typing (bind Γ b) (t.ren some) (a.ren some) :=
  renameRules.typing d ⟨some⟩ (fun _ => rfl)

def substitution : Discipline .substitute where
  Rel Γ Δ s := ∀ x, Typing Δ (s x) ((Γ x).sub s)
  atVar h x := h x
  under := by
    intro X Y Γ Δ s h a i
    have shift (t : Term _) : (t.ren some).sub (liftSub s) = (t.sub s).ren some :=
      (t.renSub some _ (fun x => (s x).ren some) (fun _ => rfl)).trans
        (t.subRen _ _ _ (fun _ => rfl)).symm
    cases i with
    | none =>
      change Typing _ (.var none) ((a.ren some).sub (liftSub s))
      rw [shift]
      exact Typing.var none
    | some x =>
      change Typing _ ((s x).ren some) (((Γ x).ren some).sub (liftSub s))
      rw [shift]
      exact weaken (h x) _

end Mode

theorem instantiate (body : Typing (bind Γ a) t b) (arg : Typing Γ x a) :
    Typing Γ (t.inst x) (b.inst x) := by
  apply Mode.substitution.typing body (extend x .var)
  have drop (a : Term _) : (a.ren some).inst x = a :=
    (a.renSub some _ .var (fun _ => rfl)).trans (a.subVar _ (fun _ => rfl))
  intro i
  cases i with
  | none =>
    change Typing Γ x ((a.ren some).inst x)
    rwa [drop]
  | some i =>
    change Typing Γ (.var i) (((Γ i).ren some).inst x)
    rw [drop]
    exact Typing.var i

end CCGo.Source
