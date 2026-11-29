import CCGo.Source.Confluence
import CCGo.Source.SubjectReductionContext

namespace CCGo.Source

-- The root relation and its closure mention only the raw syntax. A step
-- descends through exactly one subterm, including annotations and types.
inductive Compatible (root : {X : Type} → Term X → Term X → Prop) :
    {X : Type} → Term X → Term X → Prop where
  | head : root t u → Compatible root t u
  | piDomain : Compatible root a a' → Compatible root (.pi a b) (.pi a' b)
  | piBody : Compatible root b b' → Compatible root (.pi a b) (.pi a b')
  | lamDomain : Compatible root a a' → Compatible root (.lam a t) (.lam a' t)
  | lamBody : Compatible root t t' → Compatible root (.lam a t) (.lam a t')
  | appFn : Compatible root f f' → Compatible root (.app f x) (.app f' x)
  | appArg : Compatible root x x' → Compatible root (.app f x) (.app f x')
  | letDomain : Compatible root a a' → Compatible root (.letE a x t) (.letE a' x t)
  | letArg : Compatible root x x' → Compatible root (.letE a x t) (.letE a x' t)
  | letBody : Compatible root t t' → Compatible root (.letE a x t) (.letE a x t')

abbrev RawStep {X : Type} (t u : Term X) : Prop := Red t u

theorem Red.toCompatible (step : RawStep t u) : Compatible Contract t u := by
  induction step with
  | head r => exact .head r
  | piDomain _ ih => exact .piDomain ih
  | piBody _ ih => exact .piBody ih
  | lamDomain _ ih => exact .lamDomain ih
  | lamBody _ ih => exact .lamBody ih
  | fn _ ih => exact .appFn ih
  | arg _ ih => exact .appArg ih
  | letType _ ih => exact .letDomain ih
  | letVal _ ih => exact .letArg ih
  | letBody _ ih => exact .letBody ih

theorem Compatible.toRed (step : Compatible Contract t u) : RawStep t u := by
  induction step with
  | head r => exact .head r
  | piDomain _ ih => exact .piDomain ih
  | piBody _ ih => exact .piBody ih
  | lamDomain _ ih => exact .lamDomain ih
  | lamBody _ ih => exact .lamBody ih
  | appFn _ ih => exact .fn ih
  | appArg _ ih => exact .arg ih
  | letDomain _ ih => exact .letType ih
  | letArg _ ih => exact .letVal ih
  | letBody _ ih => exact .letBody ih

def RootSound (root : {X : Type} → Term X → Term X → Prop) : Prop :=
  ∀ {X : Type} {Γ : Ctx X} {t u a}, ValidContext Γ → Typing Γ t a → root t u → Equal Γ t u a

theorem compatibleEqual {root : {X : Type} → Term X → Term X → Prop} (sound : RootSound root)
    (hΓ : ValidContext Γ) (ht : Typing Γ t a) (step : Compatible root t u) :
    Equal Γ t u a := by
  match ht with
  | .var x =>
    cases step with
    | head r => exact sound hΓ (.var x) r
  | .sort i =>
    cases step with
    | head r => exact sound hΓ (.sort i) r
  | .pi ha hb =>
    cases step with
    | head r => exact sound hΓ (.pi ha hb) r
    | piDomain d => exact .pi (compatibleEqual sound hΓ ha d) (.refl hb)
    | piBody d => exact .pi (.refl ha) (compatibleEqual sound (hΓ.bind ha) hb d)
  | .lam ha hb ht =>
    cases step with
    | head r => exact sound hΓ (.lam ha hb ht) r
    | lamDomain d => exact .lam (compatibleEqual sound hΓ ha d) hb (.refl ht)
    | lamBody d => exact .lam (.refl ha) hb (compatibleEqual sound (hΓ.bind ha) ht d)
  | .app hf hx =>
    cases step with
    | head r => exact sound hΓ (.app hf hx) r
    | appFn d => exact .app (compatibleEqual sound hΓ hf d) (.refl hx)
    | appArg d => exact .app (.refl hf) (compatibleEqual sound hΓ hx d)
  | .letE ha hx ht =>
    cases step with
    | head r => exact sound hΓ (.letE ha hx ht) r
    | letDomain d => exact .letE (compatibleEqual sound hΓ ha d) (.refl hx) (.refl ht)
    | letArg d => exact .letE (.refl ha) (compatibleEqual sound hΓ hx d) (.refl ht)
    | letBody d => exact .letE (.refl ha) (.refl hx) (compatibleEqual sound (hΓ.bind ha) ht d)
  | .conv ht e => exact .conv (compatibleEqual sound hΓ ht step) e
termination_by structural ht

theorem compatiblePreserves (sound : RootSound root) (hΓ : ValidContext Γ)
    (ht : Typing Γ t a) (step : Compatible root t u) : Typing Γ u a :=
  (equalityRegular hΓ (compatibleEqual sound hΓ ht step)).2.1

-- A step in the type assigned to a term is a valid type conversion too.
theorem compatibleTypeConv (sound : RootSound root) (hΓ : ValidContext Γ)
    (ht : Typing Γ t a) (step : Compatible root a b) : Typing Γ t b := by
  obtain ⟨_, ha⟩ := typingRegular hΓ ht
  exact .conv ht (compatibleEqual sound hΓ ha step)

inductive ZetaContract : Term X → Term X → Prop where
  | zeta (a x body) : ZetaContract (.letE a x body) (body.inst x)

theorem zetaEqual (ht : Typing Γ t A) (e : t = .letE a x body) :
    Equal Γ t (body.inst x) A := by
  match ht with
  | .conv ht eq => exact .conv (zetaEqual ht e) eq
  | .letE ha hx hb =>
    cases e
    exact .zeta ha hx hb
  | .var _ | .sort _ | .pi .. | .lam .. | .app .. => cases e
termination_by structural ht

theorem zetaRootSound : RootSound ZetaContract := by
  intro X Γ t u a _ ht step
  cases step
  exact zetaEqual ht rfl

-- This includes reduction under binders and in types, with unrestricted
-- conversion in the input typing derivation.
theorem rawZetaPreserves (hΓ : ValidContext Γ) (ht : Typing Γ t a)
    (step : Compatible ZetaContract t u) : Typing Γ u a :=
  compatiblePreserves zetaRootSound hΓ ht step

-- A typing derivation can end in several conversions, each carrying its own
-- sort. Retain the chain without assuming the sorts agree.
inductive TypeConversion (Γ : Ctx X) : Term X → Term X → Prop where
  | refl : TypeConversion Γ a a
  | next : TypeConversion Γ a b → Equal Γ b c (.sort i) → TypeConversion Γ a c

namespace TypeConversion

theorem castBack (d : TypeConversion Γ a b) (ht : Typing Γ t b) : Typing Γ t a := by
  induction d with
  | refl => exact ht
  | next _ e ih => exact ih (.conv ht (.sym e))

theorem castEqual (d : TypeConversion Γ a b) (e : Equal Γ t u a) : Equal Γ t u b := by
  induction d with
  | refl => exact e
  | next _ eq ih => exact .conv ih eq

theorem inst (d : TypeConversion (bind Γ a) b c) (hx : Typing Γ x a) :
    TypeConversion Γ (b.inst x) (c.inst x) := by
  induction d with
  | refl => exact .refl
  | next _ e ih => exact .next ih (instantiateEqual e hx)

end TypeConversion

theorem lambdaGeneration (ht : Typing Γ f A) (shape : f = .lam a t) :
    ∃ b i j, Typing Γ a (.sort i) ∧ Typing (bind Γ a) b (.sort j) ∧
      Typing (bind Γ a) t b ∧ TypeConversion Γ (.pi a b) A := by
  match ht with
  | .lam ha hb hbody =>
    cases shape
    exact ⟨_, _, _, ha, hb, hbody, .refl⟩
  | .conv ht e =>
    obtain ⟨b, i, j, ha, hb, hbody, path⟩ := lambdaGeneration ht shape
    exact ⟨b, i, j, ha, hb, hbody, .next path e⟩
  | .var _ | .sort _ | .pi .. | .app .. | .letE .. => cases shape
termination_by structural ht

-- This handles a converted function whenever its component conversions
-- are available. In particular, a direct product congruence supplies them.
theorem betaWithPiComponents (ha : Typing Γ a (.sort i)) (ht : Typing (bind Γ a) t b)
    (hx : Typing Γ x a') (domain : TypeConversion Γ a a') (codomain : TypeConversion (bind Γ a) b b') :
    Equal Γ (.app (.lam a t) x) (t.inst x) (b'.inst x) := by
  have arg := domain.castBack hx
  exact (codomain.inst arg).castEqual (.beta ha ht arg)

-- Proof irrelevance and conversions through non-product expressions belong
-- to this separate inversion problem. It is an explicit theorem premise.
def PiConversionInjective : Prop :=
  ∀ {X : Type} {Γ : Ctx X} {a a' : Term X} {b b' : Term (Option X)},
    ValidContext Γ → TypeConversion Γ (.pi a b) (.pi a' b') →
    TypeConversion Γ a a' ∧ TypeConversion (bind Γ a) b b'

theorem betaEqual (injective : PiConversionInjective) (hΓ : ValidContext Γ)
    (ht : Typing Γ t A) (e : t = .app (.lam a body) x) :
    Equal Γ t (body.inst x) A := by
  match ht with
  | .conv ht eq => exact .conv (betaEqual injective hΓ ht e) eq
  | .app hf hx =>
    cases e
    obtain ⟨_, _, _, ha, _, hbody, path⟩ := lambdaGeneration hf rfl
    obtain ⟨domain, codomain⟩ := injective hΓ path
    exact betaWithPiComponents ha hbody hx domain codomain
  | .var _ | .sort _ | .pi .. | .lam .. | .letE .. => cases e
termination_by structural ht

theorem contractSound (injective : PiConversionInjective) : RootSound Contract := by
  intro X Γ t u a hΓ ht r
  cases r with
  | beta => exact betaEqual injective hΓ ht rfl
  | zeta => exact zetaEqual ht rfl

theorem rawStepPreserves (injective : PiConversionInjective) (hΓ : ValidContext Γ)
    (ht : Typing Γ t a) (step : RawStep t u) : Typing Γ u a :=
  compatiblePreserves (contractSound injective) hΓ ht step.toCompatible

-- Convert both sides of the type of (fun A => fun x : A => x) before
-- feeding it Prop. The codomain expands a let that depends on A.
private def expandedSort : Term X := .letE (.sort 2) (.sort 1) (.var none)

private def expandedFamily : Term (Option X) :=
  .letE (.sort 1) (.var none) (.pi (.var none) (.var (some none)))

example :
    let body : Term (Option Empty) := .lam (.var none) (.var none)
    let t := Term.app (.lam (.sort 1) body) (.sort 0)
    let a := expandedFamily.inst (.sort 0)
    Typing nil t a ∧ RawStep t (body.inst (.sort 0)) ∧ Typing nil (body.inst (.sort 0)) a := by
  have domain : Equal nil (.sort 1) expandedSort (.sort 2) :=
    .sym (.zeta (.sort 2) (.sort 1) (.var none))
  have codomain : Equal (bind nil (.sort 1)) (.pi (.var none) (.var (some none)))
      expandedFamily (.sort 1) := by
    have letBody : Typing (bind (bind nil (.sort 1)) (.sort 1))
        (.pi (.var none) (.var (some none))) (.sort 1) :=
      .pi (i := 1) (j := 1) (.var none) (.var (some none))
    exact .sym (.zeta (.sort 1) (Typing.var (Γ := bind nil (.sort 1)) none) letBody)
  have body : Typing (bind nil (.sort 1)) (.lam (.var none) (.var none))
      (.pi (.var none) (.var (some none))) :=
    .lam (.var none) (.var (some none)) (.var none)
  have arg := Typing.conv (.sort 0) domain
  have fn := Typing.conv (.lam (.sort 1) (.pi (.var none) (.var (some none))) body) (.pi domain codomain)
  have eq := betaWithPiComponents (.sort 1) body arg (.next .refl domain) (.next .refl codomain)
  have emptyValid : ValidContext nil := fun x => nomatch x
  exact ⟨.app fn arg, .head (.beta _ _ _), (equalityRegular emptyValid eq).2.1⟩

private inductive ProofVariable where
  | proposition | family | left | right

private def proofContext : Ctx ProofVariable
  | .proposition => .sort 0
  | .family => .pi (.var .proposition) (.sort 1)
  | .left | .right => .var .proposition

private theorem variableCannotStep (step : Red (.var x) t) : False := by
  cases step with
  | head r => cases r

private theorem neutralOnlyReducesToSelf (steps : Many Red (.app (.var f) (.var x)) t) :
    t = .app (.var f) (.var x) := by
  cases steps with
  | refl => rfl
  | head s _ =>
    cases s with
    | head r => cases r
    | fn r | arg r => exact (variableCannotStep r).elim

-- A family applied to two different proofs gives typed equal domains, but
-- the neutral applications have different beta/zeta normal forms.
theorem productEqualityNotComputational :
    ∃ (X : Type) (Γ : Ctx X) (a c : Term X) (b d : Term (Option X)),
      ValidContext Γ ∧ Equal Γ (.pi a b) (.pi c d) (.sort 1) ∧
        ¬ ComputationalEq (.pi a b) (.pi c d) := by
  have valid : ValidContext proofContext := by
    intro x
    cases x with
    | proposition => exact ⟨1, .sort 0⟩
    | family => exact ⟨2, .pi (i := 0) (j := 2) (Typing.var (Γ := proofContext) .proposition) (.sort 1)⟩
    | left | right => exact ⟨0, Typing.var (Γ := proofContext) .proposition⟩
  have proofs : Equal proofContext (.var .left) (.var .right) (.var .proposition) :=
    .proof (Typing.var (Γ := proofContext) .proposition)
      (Typing.var (Γ := proofContext) .left) (Typing.var (Γ := proofContext) .right)
  let a : Term ProofVariable := .app (.var .family) (.var .left)
  let c : Term ProofVariable := .app (.var .family) (.var .right)
  have domains : Equal proofContext a c (.sort 1) :=
    Equal.app (b := .sort 1) (.refl (Typing.var (Γ := proofContext) .family)) proofs
  refine ⟨ProofVariable, proofContext, a, c, .sort 0, .sort 0, valid, .pi domains (.refl (.sort 0)), ?_⟩
  intro h
  obtain ⟨w, left, right⟩ := (ComputationalEq.piInjective h).1.common
  have equal := (neutralOnlyReducesToSelf left).symm.trans (neutralOnlyReducesToSelf right)
  cases equal

end CCGo.Source
