import CCGo.Source.Universes

namespace CCGo.Source.Universes.Fragment

-- The unbounded source judgment admits a sort introduction at every
-- natural number. Use the same terms and rules here with introductions
-- restricted to Prop : Type(0) and Type(0) : Type(1).
-- Type(1) is the top classifier.
mutual
  inductive Typing : {X : Type} → Ctx X → Term X → Term X → Prop where
    | var (x : X) : Typing Γ (.var x) (Γ x)
    | sort (i : Fin 2) : Typing Γ (.sort i.val) (.sort (i.val + 1))
    | pi : Typing Γ a (.sort i) → Typing (bind Γ a) b (.sort j) →
        Typing Γ (.pi a b) (.sort (piLevel i j))
    | lam : Typing Γ a (.sort i) → Typing (bind Γ a) b (.sort j) →
        Typing (bind Γ a) t b → Typing Γ (.lam a t) (.pi a b)
    | app : Typing Γ f (.pi a b) → Typing Γ x a → Typing Γ (.app f x) (b.inst x)
    | letE : Typing Γ a (.sort i) → Typing Γ x a → Typing (bind Γ a) t b →
        Typing Γ (.letE a x t) (b.inst x)
    | conv : Typing Γ t a → Equal Γ a b (.sort i) → Typing Γ t b

  inductive Equal : {X : Type} → Ctx X → Term X → Term X → Term X → Prop where
    | refl : Typing Γ t a → Equal Γ t t a
    | sym : Equal Γ t u a → Equal Γ u t a
    | trans : Equal Γ t u a → Equal Γ u v a → Equal Γ t v a
    | conv : Equal Γ t u a → Equal Γ a b (.sort i) → Equal Γ t u b
    | beta : Typing Γ a (.sort i) → Typing (bind Γ a) t b → Typing Γ x a →
        Equal Γ (.app (.lam a t) x) (t.inst x) (b.inst x)
    | zeta : Typing Γ a (.sort i) → Typing Γ x a → Typing (bind Γ a) t b →
        Equal Γ (.letE a x t) (t.inst x) (b.inst x)
    | pi : Equal Γ a a' (.sort i) → Equal (bind Γ a) b b' (.sort j) →
        Equal Γ (.pi a b) (.pi a' b') (.sort (piLevel i j))
    | lam : Equal Γ a a' (.sort i) → Typing (bind Γ a) b (.sort j) →
        Equal (bind Γ a) t t' b → Equal Γ (.lam a t) (.lam a' t') (.pi a b)
    | app : Equal Γ f f' (.pi a b) → Equal Γ x x' a → Equal Γ (.app f x) (.app f' x') (b.inst x)
    | letE : Equal Γ a a' (.sort i) → Equal Γ x x' a → Equal (bind Γ a) t t' b →
        Equal Γ (.letE a x t) (.letE a' x' t') (b.inst x)
    | proof : Typing Γ p (.sort 0) → Typing Γ t p → Typing Γ u p → Equal Γ t u p
end

mutual
  theorem Typing.erase (d : Typing Γ t a) : Source.Typing Γ t a := by
    match d with
    | .var x => exact .var x
    | .sort i => exact .sort i.val
    | .pi ha hb => exact .pi ha.erase hb.erase
    | .lam ha hb ht => exact .lam ha.erase hb.erase ht.erase
    | .app hf hx => exact .app hf.erase hx.erase
    | .letE ha hx ht => exact .letE ha.erase hx.erase ht.erase
    | .conv ht e => exact .conv ht.erase e.erase
  termination_by structural d

  theorem Equal.erase (d : Equal Γ t u a) : Source.Equal Γ t u a := by
    match d with
    | .refl ht => exact .refl ht.erase
    | .sym e => exact .sym e.erase
    | .trans e f => exact .trans e.erase f.erase
    | .conv e f => exact .conv e.erase f.erase
    | .beta ha ht hx => exact .beta ha.erase ht.erase hx.erase
    | .zeta ha hx ht => exact .zeta ha.erase hx.erase ht.erase
    | .pi ea eb => exact .pi ea.erase eb.erase
    | .lam ea hb et => exact .lam ea.erase hb.erase et.erase
    | .app ef ex => exact .app ef.erase ex.erase
    | .letE ea ex et => exact .letE ea.erase ex.erase et.erase
    | .proof hp ht hu => exact .proof hp.erase ht.erase hu.erase
  termination_by structural d
end

open Term

noncomputable def eval (t : Term X) (ρ : X → Value) : Value :=
  match t with
  | .var x => ρ x
  | .sort i => Universes.sort i
  | .pi a b => Sets.product (eval a ρ) (fun x => eval b (extend x ρ))
  | .lam a b => Sets.trace (eval a ρ) (fun x => eval b (extend x ρ))
  | .app f x => Sets.applyGraph (eval f ρ) (eval x ρ)
  | .letE _ x b => eval b (extend (eval x ρ) ρ)

theorem evalRen (t : Term X) (r : X → Y) (ρ : Y → Value) (τ : X → Value)
    (h : ∀ x, ρ (r x) = τ x) : eval (t.ren r) ρ = eval t τ := by
  induction t generalizing Y with
  | var x => exact h x
  | sort => rfl
  | pi _ _ ha hb =>
    simp only [ren, eval, ha r ρ τ h]
    exact Sets.productExt (fun x _ => hb _ _ _ (Option.rec rfl h))
  | lam _ _ ha hb =>
    simp only [ren, eval, ha r ρ τ h]
    exact Sets.traceExt (fun x _ => hb _ _ _ (Option.rec rfl h))
  | app _ _ hf hx => simp only [ren, eval, hf r ρ τ h, hx r ρ τ h]
  | letE _ _ _ _ hx hb =>
    simp only [ren, eval, hx r ρ τ h]
    exact hb _ _ _ (Option.rec rfl h)

theorem evalSub (t : Term X) (s : X → Term Y) (ρ : Y → Value) (τ : X → Value)
    (h : ∀ x, eval (s x) ρ = τ x) : eval (t.sub s) ρ = eval t τ := by
  have lift {X Y : Type} {s : X → Term Y} {ρ : Y → Value} {τ : X → Value}
      (h : ∀ x, eval (s x) ρ = τ x) (v : Value) :
      ∀ i, eval (liftSub s i) (extend v ρ) = extend v τ i :=
    Option.rec rfl (fun i => (evalRen (s i) some _ ρ (fun _ => rfl)).trans (h i))
  induction t generalizing Y with
  | var x => exact h x
  | sort => rfl
  | pi _ _ ha hb =>
    simp only [sub, eval, ha s ρ τ h]
    exact Sets.productExt (fun x _ => hb _ _ _ (lift h x))
  | lam _ _ ha hb =>
    simp only [sub, eval, ha s ρ τ h]
    exact Sets.traceExt (fun x _ => hb _ _ _ (lift h x))
  | app _ _ hf hx => simp only [sub, eval, hf s ρ τ h, hx s ρ τ h]
  | letE _ _ _ _ hx hb =>
    simp only [sub, eval, hx s ρ τ h]
    exact hb _ _ _ (lift h _)

theorem evalInst (b : Term (Option X)) (a : Term X) (ρ : X → Value) :
    eval (b.inst a) ρ = eval b (extend (eval a ρ) ρ) :=
  evalSub b _ _ _ (Option.rec rfl (fun _ => rfl))

def Fits (Γ : Ctx X) (ρ : X → Value) := ∀ x, (ρ x).Mem (eval (Γ x) ρ)

theorem fitsBind {Γ : Ctx X} {ρ : X → Value} (h : Fits Γ ρ) (hv : v.Mem (eval a ρ)) :
    Fits (bind Γ a) (extend v ρ) := by
  intro x
  cases x with
  | none => simpa only [bind, extend, evalRen a some (extend v ρ) ρ (fun _ => rfl)] using hv
  | some x => simpa only [bind, extend, evalRen (Γ x) some (extend v ρ) ρ (fun _ => rfl)] using h x

def Valid (Γ : Ctx X) (t a : Term X) :=
  ∀ ρ, Fits Γ ρ → (eval t ρ).Mem (eval a ρ)
def ValidEq (Γ : Ctx X) (t v a : Term X) :=
  ∀ ρ, Fits Γ ρ → (eval t ρ).Mem (eval a ρ) ∧ eval t ρ = eval v ρ

mutual
  theorem sound (d : Typing Γ t a) : Valid Γ t a := by
    intro ρ h
    match d with
    | .var x => exact h x
    | .sort i => exact sortMem i
    | .pi ha hb => exact piMem (sound ha ρ h) (fun x hx => sound hb _ (fitsBind h hx))
    | .lam _ _ ht => exact Sets.lamMem (fun x hx => sound ht _ (fitsBind h hx))
    | .app hf hx =>
      rw [evalInst]
      exact Sets.appMem (sound hf ρ h) (sound hx ρ h)
    | .letE _ hx ht =>
      rw [evalInst]
      exact sound ht _ (fitsBind h (sound hx ρ h))
    | .conv ht e => exact (equalSound e ρ h).2 ▸ sound ht ρ h

  termination_by structural d

  theorem equalSound (d : Equal Γ t v a) : ValidEq Γ t v a := by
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
      simp only [eval, evalInst, Sets.beta hx']
      exact ⟨sound ht _ (fitsBind h hx'), trivial⟩
    | .zeta _ hx ht =>
      simp only [eval, evalInst]
      exact ⟨sound ht _ (fitsBind h (sound hx ρ h)), trivial⟩
    | .pi ea eb =>
      obtain ⟨ha, e⟩ := equalSound ea ρ h
      refine ⟨piMem ha (fun x hx => (equalSound eb _ (fitsBind h hx)).1), ?_⟩
      simp only [eval, ← e]
      exact Sets.productExt (fun x hx => (equalSound eb _ (fitsBind h hx)).2)
    | .lam ea _ et =>
      refine ⟨Sets.lamMem (fun x hx => (equalSound et _ (fitsBind h hx)).1), ?_⟩
      simp only [eval, ← (equalSound ea ρ h).2]
      exact Sets.traceExt (fun x hx => (equalSound et _ (fitsBind h hx)).2)
    | .app ef ex =>
      rw [evalInst]
      obtain ⟨hf, he⟩ := equalSound ef ρ h
      obtain ⟨hx, e⟩ := equalSound ex ρ h
      exact ⟨Sets.appMem hf hx, by simp only [eval, he, e]⟩
    | .letE _ ex et =>
      obtain ⟨hx, e⟩ := equalSound ex ρ h
      simp only [eval, evalInst, ← e]
      exact equalSound et _ (fitsBind h hx)
    | .proof hp ht hu =>
      have p := sound hp ρ h
      have t := sound ht ρ h
      exact ⟨t, (Sets.proofZero p t).trans (Sets.proofZero p (sound hu ρ h)).symm⟩
  termination_by structural d
end

theorem noClosedChurchFalse (t : Term Empty) : ¬ Typing nil t churchFalse := by
  intro d
  have f := sound d Empty.elim (fun x => nomatch x)
  exact Sets.memZero _ (Sets.appMem (b := fun x => x) f Sets.emptyProp)

theorem noTopSortIntro : ¬ Typing nil (.sort 2) (.sort 3) := by
  intro d
  exact topSortNotMem (sound d Empty.elim (fun x => nomatch x))

-- Type(0) may occur as a domain. The dependent product over it is
-- classified by Type(1), without introducing Type(1) as a term.
def polymorphicIdentityType : Term Empty := .pi (.sort 1) (.pi (.var none) (.var (some none)))

theorem polymorphicIdentityTypeTyped : Typing nil polymorphicIdentityType (.sort 2) := by
  apply Typing.pi (i := 2) (j := 1)
  · exact Typing.sort ⟨1, by decide⟩
  · apply Typing.pi (i := 1) (j := 1)
    · exact Typing.var none
    · exact Typing.var (some none)

def polymorphicIdentity : Term Empty := .lam (.sort 1) (.lam (.var none) (.var none))

theorem polymorphicIdentityTyped : Typing nil polymorphicIdentity polymorphicIdentityType := by
  apply Typing.lam (i := 2) (j := 1)
  · exact Typing.sort ⟨1, by decide⟩
  · apply Typing.pi (i := 1) (j := 1)
    · exact Typing.var none
    · exact Typing.var (some none)
  · exact Typing.lam (i := 1) (j := 1) (.var none) (.var (some none)) (.var none)

end CCGo.Source.Universes.Fragment
