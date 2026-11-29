import CCGo.Source.Preservation

namespace CCGo.Source

-- The raw contractions have no typing premise. The zeta theorem also
-- handles a final conversion to any type the original term could have.
inductive Contract : Term X → Term X → Prop where
  | beta (a body arg) : Contract (.app (.lam a body) arg) (body.inst arg)
  | zeta (a arg body) : Contract (.letE a arg body) (body.inst arg)

theorem zetaPreserves (ht : Typing Γ t A) (e : t = .letE a x body) :
    Typing Γ (body.inst x) A := by
  match ht with
  | .conv ht eq => exact .conv (zetaPreserves ht e) eq
  | .letE _ hx hb =>
    cases e
    exact instantiate hb hx
  | .var _ | .sort _ | .pi .. | .lam .. | .app .. => cases e
termination_by structural ht

-- The result type of a dependent application moves when its argument steps.
-- Encode congruence of substitution using lambda, application, and beta.
theorem instCongr (ha : Typing Γ a (.sort i)) (hb : Typing (bind Γ a) b (.sort j))
    (hx : Typing Γ x a) (hy : Typing Γ y a) (e : Equal Γ x y a) :
    Equal Γ (b.inst x) (b.inst y) (.sort j) := by
  have f : Typing Γ (.lam a b) (.pi a (.sort j)) := .lam ha (.sort j) hb
  exact .trans (.sym (.beta ha hb hx)) (.trans (.app (.refl f) e) (.beta ha hb hy))

-- Compatible steps in computational positions. The beta rule retains the
-- introduction premises of the redex. The result type may be converted.
inductive Step : {X : Type} → Ctx X → Term X → Term X → Term X → Prop where
  | beta : Typing Γ a (.sort i) → Typing (bind Γ a) b (.sort j) →
      Typing (bind Γ a) t b → Typing Γ x a →
      Step Γ (.app (.lam a t) x) (t.inst x) (b.inst x)
  | zeta : Typing Γ a (.sort i) → Typing Γ x a → Typing (bind Γ a) t b →
      Step Γ (.letE a x t) (t.inst x) (b.inst x)
  | fn : Step Γ f g (.pi a b) → Typing Γ x a → Step Γ (.app f x) (.app g x) (b.inst x)
  | arg : Typing Γ a (.sort i) → Typing (bind Γ a) b (.sort j) → Typing Γ f (.pi a b) →
      Step Γ x y a → Step Γ (.app f x) (.app f y) (b.inst x)
  | body : Typing Γ a (.sort i) → Typing (bind Γ a) b (.sort j) → Step (bind Γ a) t v b →
      Step Γ (.lam a t) (.lam a v) (.pi a b)
  | conv : Step Γ t v a → Equal Γ a b (.sort i) → Step Γ t v b

theorem preservation (d : Step Γ t v a) : Typing Γ t a ∧ Typing Γ v a ∧ Equal Γ t v a := by
  induction d with
  | beta ha hb ht hx => exact ⟨.app (.lam ha hb ht) hx, instantiate ht hx, .beta ha ht hx⟩
  | zeta ha hx ht => exact ⟨.letE ha hx ht, instantiate ht hx, .zeta ha hx ht⟩
  | fn _ hx ih => exact ⟨.app ih.1 hx, .app ih.2.1 hx, .app ih.2.2 (.refl hx)⟩
  | arg ha hb hf _ ih =>
    have eq := instCongr ha hb ih.1 ih.2.1 ih.2.2
    exact ⟨.app hf ih.1, .conv (.app hf ih.2.1) (.sym eq), .app (.refl hf) ih.2.2⟩
  | body ha hb _ ih => exact ⟨.lam ha hb ih.1, .lam ha hb ih.2.1, .lam (.refl ha) hb ih.2.2⟩
  | conv _ eq ih => exact ⟨.conv ih.1 eq, .conv ih.2.1 eq, .conv ih.2.2 eq⟩

end CCGo.Source
