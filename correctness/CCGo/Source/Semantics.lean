import CCGo.Source.Syntax

namespace CCGo.Source

-- A membership model describes the objects at every sort. In particular the
-- carrier of a proposition has at most one member. The empty proposition is
-- an object at sort zero; its emptiness is independent of source derivations.
structure Model (V : Type u) where
  mem : V → V → Prop
  sort : Nat → V
  pi : V → (V → V) → V
  lam : V → (V → V) → V
  app : V → V → V
  sortMem : ∀ i, mem (sort i) (sort (i+1))
  piMem : ∀ {a b i j}, mem a (sort i) → (∀ x, mem x a → mem (b x) (sort j)) →
    mem (pi a b) (sort (piLevel i j))
  lamMem : ∀ {a f b}, (∀ x, mem x a → mem (f x) (b x)) → mem (lam a f) (pi a b)
  appMem : ∀ {a b f x}, mem f (pi a b) → mem x a → mem (app f x) (b x)
  beta : ∀ {a f x}, mem x a → app (lam a f) x = f x
  piExt : ∀ {a b c}, (∀ x, mem x a → b x = c x) → pi a b = pi a c
  lamExt : ∀ {a f g}, (∀ x, mem x a → f x = g x) → lam a f = lam a g
  irrelevant : ∀ {p t v}, mem p (sort 0) → mem t p → mem v p → t = v
  empty : V
  emptyProp : mem empty (sort 0)
  noMember : ∀ x, ¬mem x empty

namespace Model

variable {V : Type u} (M : Model V)
open Term

def eval (t : Term X) (ρ : X → V) : V :=
  match t with
  | .var x => ρ x
  | .sort i => M.sort i
  | .pi a b => M.pi (eval a ρ) (fun x => eval b (extend x ρ))
  | .lam a b => M.lam (eval a ρ) (fun x => eval b (extend x ρ))
  | .app f x => M.app (eval f ρ) (eval x ρ)
  | .letE _ x b => eval b (extend (eval x ρ) ρ)

private theorem piCongr {a a' b c} (ha : a = a') (hb : ∀ x, M.mem x a → b x = c x) :
    M.pi a b = M.pi a' c := by subst a'; exact M.piExt hb

private theorem lamCongr {a a' f g} (ha : a = a') (hb : ∀ x, M.mem x a → f x = g x) :
    M.lam a f = M.lam a' g := by subst a'; exact M.lamExt hb

private theorem appCongr {f g x y} (hf : f = g) (hx : x = y) : M.app f x = M.app g y :=
  congr (congrArg M.app hf) hx

theorem evalRen (t : Term X) (r : X → Y) (ρ : Y → V) (τ : X → V)
    (h : ∀ x, ρ (r x) = τ x) : M.eval (t.ren r) ρ = M.eval t τ := by
  induction t generalizing Y with
  | var x => exact h x
  | sort => rfl
  | pi _ _ ha hb =>
    exact M.piCongr (ha r ρ τ h) (fun x _ => hb _ _ _ (Option.rec rfl h))
  | lam _ _ ha hb =>
    exact M.lamCongr (ha r ρ τ h) (fun x _ => hb _ _ _ (Option.rec rfl h))
  | app _ _ hf hx => exact M.appCongr (hf r ρ τ h) (hx r ρ τ h)
  | letE _ _ _ _ hx hb =>
    exact hb _ _ _ (Option.rec (hx r ρ τ h) h)

theorem evalSub (t : Term X) (s : X → Term Y) (ρ : Y → V) (τ : X → V)
    (h : ∀ x, M.eval (s x) ρ = τ x) : M.eval (t.sub s) ρ = M.eval t τ := by
  have lift {X Y : Type} {s : X → Term Y} {ρ : Y → V} {τ : X → V}
      (h : ∀ x, M.eval (s x) ρ = τ x) (v : V) :
      ∀ i, M.eval (liftSub s i) (extend v ρ) = extend v τ i :=
    Option.rec rfl (fun i => (M.evalRen (s i) some _ ρ (fun _ => rfl)).trans (h i))
  induction t generalizing Y with
  | var x => exact h x
  | sort => rfl
  | pi _ _ ha hb =>
    exact M.piCongr (ha s ρ τ h) (fun x _ => hb _ _ _ (lift h x))
  | lam _ _ ha hb =>
    exact M.lamCongr (ha s ρ τ h) (fun x _ => hb _ _ _ (lift h x))
  | app _ _ hf hx => exact M.appCongr (hf s ρ τ h) (hx s ρ τ h)
  | letE _ _ _ _ hx hb =>
    unfold sub eval
    rw [hx s ρ τ h]
    exact hb _ _ _ (lift h _)

theorem evalInst (b : Term (Option X)) (a : Term X) (ρ : X → V) :
    M.eval (b.inst a) ρ = M.eval b (extend (M.eval a ρ) ρ) :=
  M.evalSub b _ _ _ (Option.rec rfl (fun _ => rfl))

def Fits (Γ : Ctx X) (ρ : X → V) := ∀ x, M.mem (ρ x) (M.eval (Γ x) ρ)

theorem fitsBind {Γ : Ctx X} {ρ : X → V} (h : M.Fits Γ ρ) (hv : M.mem v (M.eval a ρ)) :
    M.Fits (bind Γ a) (extend v ρ) := by
  intro x
  cases x with
  | none => simpa only [bind, extend, M.evalRen a some (extend v ρ) ρ (fun _ => rfl)] using hv
  | some x => simpa only [bind, extend, M.evalRen (Γ x) some (extend v ρ) ρ (fun _ => rfl)] using h x

-- Both judgments are syntax-directed inductive relations. Neither has a
-- premise about V, evaluation, or an interpretation in Lean.
def Valid (Γ : Ctx X) (t a : Term X) :=
  ∀ ρ, M.Fits Γ ρ → M.mem (M.eval t ρ) (M.eval a ρ)
def ValidEq (Γ : Ctx X) (t v a : Term X) :=
  ∀ ρ, M.Fits Γ ρ → M.mem (M.eval t ρ) (M.eval a ρ) ∧ M.eval t ρ = M.eval v ρ

mutual
  theorem sound (d : Typing Γ t a) : M.Valid Γ t a := by
    intro ρ h
    match d with
    | .var x => exact h x
    | .sort i => exact M.sortMem i
    | .pi ha hb => exact M.piMem (sound ha ρ h) (fun x hx => sound hb _ (M.fitsBind h hx))
    | .lam _ _ ht => exact M.lamMem (fun x hx => sound ht _ (M.fitsBind h hx))
    | .app hf hx =>
      rw [M.evalInst]
      exact M.appMem (sound hf ρ h) (sound hx ρ h)
    | .letE _ hx ht =>
      rw [M.evalInst]
      exact sound ht _ (M.fitsBind h (sound hx ρ h))
    | .conv ht e => exact (equalSound e ρ h).2 ▸ sound ht ρ h

  termination_by structural d

  theorem equalSound (d : Equal Γ t v a) : M.ValidEq Γ t v a := by
    intro ρ h
    match d with
    | .refl ht => exact ⟨sound ht ρ h, rfl⟩
    | .sym e =>
      obtain ⟨ht, he⟩ := equalSound e ρ h
      exact ⟨he ▸ ht, he.symm⟩
    | .trans e f => exact ⟨(equalSound e ρ h).1, (equalSound e ρ h).2.trans (equalSound f ρ h).2⟩
    | .conv e f => exact ⟨(equalSound f ρ h).2 ▸ (equalSound e ρ h).1, (equalSound e ρ h).2⟩
    | .beta _ ht hx =>
      have hx' := sound hx ρ h
      constructor
      · rw [M.evalInst]
        change M.mem (M.app (M.lam _ _) _) _
        rw [M.beta hx']
        exact sound ht _ (M.fitsBind h hx')
      · exact (M.beta hx').trans (M.evalInst _ _ _).symm
    | .zeta _ hx ht =>
      constructor
      · rw [M.evalInst]
        exact sound ht _ (M.fitsBind h (sound hx ρ h))
      · exact (M.evalInst _ _ _).symm
    | .pi ea eb =>
      obtain ⟨ha, e⟩ := equalSound ea ρ h
      refine ⟨M.piMem ha (fun x hx => (equalSound eb _ (M.fitsBind h hx)).1), ?_⟩
      exact M.piCongr e (fun x hx => (equalSound eb _ (M.fitsBind h hx)).2)
    | .lam ea _ et =>
      refine ⟨M.lamMem (fun x hx => (equalSound et _ (M.fitsBind h hx)).1), ?_⟩
      exact M.lamCongr (equalSound ea ρ h).2 (fun x hx => (equalSound et _ (M.fitsBind h hx)).2)
    | .app ef ex =>
      rw [M.evalInst]
      obtain ⟨hf, he⟩ := equalSound ef ρ h
      obtain ⟨hx, e⟩ := equalSound ex ρ h
      exact ⟨M.appMem hf hx, M.appCongr he e⟩
    | .letE _ ex et =>
      obtain ⟨hx, e⟩ := equalSound ex ρ h
      simp only [eval, M.evalInst, ← e]
      exact equalSound et _ (M.fitsBind h hx)
    | .proof hp ht hu =>
      exact ⟨sound ht ρ h, M.irrelevant (sound hp ρ h) (sound ht ρ h) (sound hu ρ h)⟩
  termination_by structural d
end

include M in
theorem noClosedChurchFalse (t : Term Empty) : ¬ Typing nil t churchFalse := by
  intro d
  have f := M.sound d Empty.elim (fun x => nomatch x)
  exact M.noMember _ (M.appMem (b := fun x => x) f M.emptyProp)

end Model
end CCGo.Source
