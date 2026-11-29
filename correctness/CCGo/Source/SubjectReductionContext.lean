import CCGo.Source.Reduction

namespace CCGo.Source

-- Context validity excludes variables assigned arbitrary untyped annotations.
def ValidContext (Γ : Ctx X) : Prop := ∀ x, ∃ i, Typing Γ (Γ x) (.sort i)

theorem ValidContext.bind {Γ : Ctx X} (hΓ : ValidContext Γ) (ha : Typing Γ a (.sort i)) :
    ValidContext (Source.bind Γ a) := by
  intro x
  cases x with
  | none => exact ⟨i, Mode.weaken ha a⟩
  | some x =>
    obtain ⟨j, hx⟩ := hΓ x
    exact ⟨j, Mode.weaken hx a⟩

-- Change the head annotation using the identity substitution. Older variable
-- annotations are syntactically unchanged.
private theorem idSub (t : Term X) : t.sub Term.var = t := t.subVar _ (fun _ => rfl)

private theorem bindSubstitution (e : Equal Γ a a' (.sort i)) :
    Mode.substitution.Rel (bind Γ a) (bind Γ a') Term.var := by
  intro x
  change Typing (bind Γ a') (.var x) (((bind Γ a) x).sub Term.var)
  rw [idSub]
  cases x with
  | none =>
    exact .conv (.var none) (Mode.renameRules.equality (.sym e) ⟨some⟩ (fun _ => rfl))
  | some x => exact .var (some x)

theorem typingBindConv (ht : Typing (bind Γ a) t b) (e : Equal Γ a a' (.sort i)) :
    Typing (bind Γ a') t b := by
  simpa only [Mode.act, idSub] using Mode.substitution.typing ht Term.var (bindSubstitution e)

theorem equalBindConv (ht : Equal (bind Γ a) t u b) (e : Equal Γ a a' (.sort i)) :
    Equal (bind Γ a') t u b := by
  simpa only [Mode.act, idSub] using Mode.substitution.equality ht Term.var (bindSubstitution e)

-- Formation inversion extracts the original premises even if the judgment
-- converts the sort of the product. It needs no injectivity of conversion.
theorem piFormation (ht : Typing Γ t A) (shape : t = .pi a b) :
    ∃ i j, Typing Γ a (.sort i) ∧ Typing (bind Γ a) b (.sort j) := by
  match ht with
  | .pi ha hb =>
    cases shape
    exact ⟨_, _, ha, hb⟩
  | .conv ht _ => exact piFormation ht shape
  | .var _ | .sort _ | .lam .. | .app .. | .letE .. => cases shape
termination_by structural ht

theorem instantiateEqual (body : Equal (bind Γ a) t u b) (arg : Typing Γ x a) :
    Equal Γ (t.inst x) (u.inst x) (b.inst x) := by
  exact Mode.substitution.equality body (Term.extend x Term.var) (fun i => instantiate (.var i) arg)

-- A valid context supplies the variable case of type regularity. Equality
-- simultaneously provides a type for each endpoint and a sort for its type.
mutual
  theorem typingRegular (hΓ : ValidContext Γ) (d : Typing Γ t a) :
      ∃ i, Typing Γ a (.sort i) := by
    match d with
    | .var x => exact hΓ x
    | .sort i => exact ⟨i + 2, .sort (i + 1)⟩
    | .pi _ _ => exact ⟨_, .sort _⟩
    | .lam ha hb _ => exact ⟨_, .pi ha hb⟩
    | .app hf hx =>
      obtain ⟨_, hpi⟩ := typingRegular hΓ hf
      obtain ⟨_, j, _, hb⟩ := piFormation hpi rfl
      exact ⟨j, instantiate hb hx⟩
    | .letE ha hx ht =>
      obtain ⟨j, hb⟩ := typingRegular (hΓ.bind ha) ht
      exact ⟨j, instantiate hb hx⟩
    | .conv _ e => exact ⟨_, (equalityRegular hΓ e).2.1⟩
  termination_by structural d

  theorem equalityRegular (hΓ : ValidContext Γ) (d : Equal Γ t u a) :
      Typing Γ t a ∧ Typing Γ u a ∧ ∃ i, Typing Γ a (.sort i) := by
    match d with
    | .refl ht => exact ⟨ht, ht, typingRegular hΓ ht⟩
    | .sym e =>
      obtain ⟨ht, hu, ha⟩ := equalityRegular hΓ e
      exact ⟨hu, ht, ha⟩
    | .trans e f =>
      obtain ⟨ht, _, ha⟩ := equalityRegular hΓ e
      exact ⟨ht, (equalityRegular hΓ f).2.1, ha⟩
    | .conv e f =>
      obtain ⟨ht, hu, _⟩ := equalityRegular hΓ e
      exact ⟨.conv ht f, .conv hu f, _, (equalityRegular hΓ f).2.1⟩
    | .beta ha ht hx =>
      obtain ⟨j, hb⟩ := typingRegular (hΓ.bind ha) ht
      exact ⟨.app (.lam ha hb ht) hx, instantiate ht hx, j, instantiate hb hx⟩
    | .zeta ha hx ht =>
      obtain ⟨j, hb⟩ := typingRegular (hΓ.bind ha) ht
      exact ⟨.letE ha hx ht, instantiate ht hx, j, instantiate hb hx⟩
    | .pi ea eb =>
      obtain ⟨ha, ha', _⟩ := equalityRegular hΓ ea
      obtain ⟨hb, hb', _⟩ := equalityRegular (hΓ.bind ha) eb
      exact ⟨.pi ha hb, .pi ha' (typingBindConv hb' ea), _, .sort _⟩
    | .lam ea hb et =>
      obtain ⟨ha, ha', _⟩ := equalityRegular hΓ ea
      obtain ⟨ht, hu, _⟩ := equalityRegular (hΓ.bind ha) et
      have moved := Typing.lam ha' (typingBindConv hb ea) (typingBindConv hu ea)
      exact ⟨.lam ha hb ht, .conv moved (.sym (.pi ea (.refl hb))), _, .pi ha hb⟩
    | .app ef ex =>
      obtain ⟨hf, hf', _, hpi⟩ := equalityRegular hΓ ef
      obtain ⟨hx, hx', _⟩ := equalityRegular hΓ ex
      obtain ⟨_, j, ha, hb⟩ := piFormation hpi rfl
      have eq := instCongr ha hb hx hx' ex
      exact ⟨.app hf hx, .conv (.app hf' hx') (.sym eq), j, instantiate hb hx⟩
    | .letE ea ex et =>
      obtain ⟨ha, ha', _⟩ := equalityRegular hΓ ea
      obtain ⟨hx, hx', _⟩ := equalityRegular hΓ ex
      obtain ⟨ht, hu, j, hb⟩ := equalityRegular (hΓ.bind ha) et
      have eq := instCongr ha hb hx hx' ex
      have moved := Typing.letE ha' (.conv hx' ea) (typingBindConv hu ea)
      exact ⟨.letE ha hx ht, .conv moved (.sym eq), j, instantiate hb hx⟩
    | .proof hp ht hu => exact ⟨ht, hu, 0, hp⟩
  termination_by structural d
end

end CCGo.Source
