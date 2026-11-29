import CCGo.Inductive

namespace CCGo.Logic

universe u

def Idx : Nat → Type
  | 0 => Empty
  | n+1 => Option (Idx n)

-- Proposition variables are de Bruijn indices. Value domains and atomic
-- predicates are parameters of the model, so a predicate may depend on a value.
inductive Formula : Nat → Type (u+1) where
  | var : Idx n → Formula n
  | atom : Prop → Formula n
  | bot : Formula n
  | imp : Formula n → Formula n → Formula n
  | and : Formula n → Formula n → Formula n
  | or : Formula n → Formula n → Formula n
  | allProp : Formula (n+1) → Formula n
  | allVal (A : Type u) : (A → Formula n) → Formula n
  | existsVal (A : Type u) : (A → Formula n) → Formula n

namespace Formula

def cons (a : α) (ρ : Idx n → α) : Idx (n+1) → α
  | none => a
  | some i => ρ i

def up (f : Idx n → Idx m) : Idx (n+1) → Idx (m+1) :=
  cons none (fun i => some (f i))

def rename (a : Formula n) (f : Idx n → Idx m) : Formula m :=
  match a with
  | .var i => .var (f i)
  | .atom P => .atom P
  | .bot => .bot
  | .imp b c => .imp (b.rename f) (c.rename f)
  | .and b c => .and (b.rename f) (c.rename f)
  | .or b c => .or (b.rename f) (c.rename f)
  | .allProp b => .allProp (b.rename (up f))
  | .allVal A b => .allVal A (fun x => (b x).rename f)
  | .existsVal A b => .existsVal A (fun x => (b x).rename f)

def liftSub (s : Idx n → Formula m) : Idx (n+1) → Formula (m+1) :=
  cons (.var none) (fun i => (s i).rename some)

def subst (a : Formula n) (s : Idx n → Formula m) : Formula m :=
  match a with
  | .var i => s i
  | .atom P => .atom P
  | .bot => .bot
  | .imp b c => .imp (b.subst s) (c.subst s)
  | .and b c => .and (b.subst s) (c.subst s)
  | .or b c => .or (b.subst s) (c.subst s)
  | .allProp b => .allProp (b.subst (liftSub s))
  | .allVal A b => .allVal A (fun x => (b x).subst s)
  | .existsVal A b => .existsVal A (fun x => (b x).subst s)

def holds (a : Formula n) (ρ : Idx n → Prop) : Prop :=
  match a with
  | .var i => ρ i
  | .atom P => P
  | .bot => False
  | .imp b c => b.holds ρ → c.holds ρ
  | .and b c => b.holds ρ ∧ c.holds ρ
  | .or b c => b.holds ρ ∨ c.holds ρ
  | .allProp b => ∀ P : Prop, b.holds (cons P ρ)
  | .allVal A b => ∀ x : A, (b x).holds ρ
  | .existsVal A b => ∃ x : A, (b x).holds ρ

-- Logical equivalence under each valuation suffices, even under a binder.
theorem renameHolds (a : Formula n) (f : Idx n → Idx m) (ρ : Idx m → Prop)
    (τ : Idx n → Prop) (h : ∀ i, ρ (f i) ↔ τ i) : (a.rename f).holds ρ ↔ a.holds τ := by
  induction a generalizing m with
  | var i => exact h i
  | atom | bot => exact Iff.rfl
  | imp _ _ hb hc => exact imp_congr (hb _ _ _ h) (hc _ _ _ h)
  | and _ _ hb hc => exact and_congr (hb _ _ _ h) (hc _ _ _ h)
  | or _ _ hb hc => exact or_congr (hb _ _ _ h) (hc _ _ _ h)
  | existsVal _ _ ih => exact exists_congr (fun x => ih x _ _ _ h)
  | allVal _ _ ih => exact forall_congr' (fun x => ih x _ _ _ h)
  | allProp _ ih =>
    apply forall_congr'
    intro P
    apply ih (up f) (cons P ρ) (cons P τ)
    exact Option.rec Iff.rfl h

theorem substHolds (a : Formula n) (s : Idx n → Formula m) (ρ : Idx m → Prop)
    (τ : Idx n → Prop) (h : ∀ i, (s i).holds ρ ↔ τ i) : (a.subst s).holds ρ ↔ a.holds τ := by
  induction a generalizing m with
  | var i => exact h i
  | atom | bot => exact Iff.rfl
  | imp _ _ hb hc => exact imp_congr (hb _ _ _ h) (hc _ _ _ h)
  | and _ _ hb hc => exact and_congr (hb _ _ _ h) (hc _ _ _ h)
  | or _ _ hb hc => exact or_congr (hb _ _ _ h) (hc _ _ _ h)
  | existsVal _ _ ih => exact exists_congr (fun x => ih x _ _ _ h)
  | allVal _ _ ih => exact forall_congr' (fun x => ih x _ _ _ h)
  | allProp _ ih =>
    apply forall_congr'
    intro P
    apply ih (liftSub s) (cons P ρ) (cons P τ)
    exact Option.rec Iff.rfl (fun i =>
      ((s i).renameHolds (m := _+1) some (cons P ρ) ρ (fun _ => Iff.rfl)).trans (h i))

end Formula

open Formula
open CCGo.Inductive

-- These are proof rules. In particular there is no rule introducing an
-- arbitrary Lean proof of an atomic proposition as a source derivation.
inductive Derives : {n : Nat} → List (Formula.{u} n) → Formula.{u} n → Prop where
  | hyp : a ∈ Γ → Derives Γ a
  | absurd : Derives Γ .bot → Derives Γ a
  | impI : Derives (a :: Γ) b → Derives Γ (.imp a b)
  | impE : Derives Γ (.imp a b) → Derives Γ a → Derives Γ b
  | pair : Derives Γ a → Derives Γ b → Derives Γ (.and a b)
  | fst : Derives Γ (.and a b) → Derives Γ a
  | snd : Derives Γ (.and a b) → Derives Γ b
  | inl : Derives Γ a → Derives Γ (.or a b)
  | inr : Derives Γ b → Derives Γ (.or a b)
  | casesOr : Derives Γ (.or a b) → Derives (a :: Γ) c → Derives (b :: Γ) c → Derives Γ c
  | propI {Γ : List (Formula n)} : Derives (Γ.map (fun a => a.rename some)) b →
      Derives Γ (.allProp b)
  | propE {b : Formula (n+1)} : Derives Γ (.allProp b) → (a : Formula n) →
      Derives Γ (b.subst (cons a .var))
  | valI : (∀ x : A, Derives Γ (b x)) → Derives Γ (.allVal A b)
  | valE : Derives Γ (.allVal A b) → (x : A) → Derives Γ (b x)
  | existsI (x : A) : Derives Γ (b x) → Derives Γ (.existsVal A b)
  | existsE : Derives Γ (.existsVal A b) → (∀ x, Derives (b x :: Γ) c) → Derives Γ c
  | refl {A : Type u} (x : A) : Derives Γ (.atom (x = x))
  | eqE {A : Type u} {x y : A} (b : A → Formula n) :
      Derives Γ (.atom (x = y)) → Derives Γ (b x) → Derives Γ (b y)
  | ctor {I : Type u} {σ : Signature.{u+1,u,u,u} I} (c : σ.Tag) (a : σ.Payload c) :
      (∀ j, Derives Γ (.atom (Evidence σ (σ.childIndex c a j)))) →
      Derives Γ (.atom (Evidence σ (σ.result c a)))
  | switchProp {I : Type u} {σ : Signature.{u+1,u,u,u} I} {i : I} :
      Derives Γ (.atom (Evidence σ i)) →
      (∀ c a, σ.result c a = i →
        Derives (.atom (∀ j, Evidence σ (σ.childIndex c a j)) :: Γ) b) → Derives Γ b

private theorem mapEnv {Γ : List α} {f : α → β} {P : β → Prop}
    (env : ∀ a ∈ Γ, P (f a)) : ∀ b ∈ Γ.map f, P b := by
  induction Γ with
  | nil => exact fun _ h => nomatch h
  | cons a Γ ih =>
    intro b hb
    cases hb with
    | head => exact env a (.head _)
    | tail _ h => exact ih (fun x hx => env x (.tail a hx)) b h

private theorem extendEnv {Γ : List α} {P : α → Prop} (head : P a)
    (tail : ∀ x ∈ Γ, P x) : ∀ x ∈ a :: Γ, P x := by
  intro x hx
  cases hx with
  | head => exact head
  | tail _ h => exact tail _ h

theorem sound {Γ : List (Formula.{u} n)} {a : Formula n} (d : Derives Γ a) (ρ : Idx n → Prop)
    (env : ∀ p ∈ Γ, p.holds ρ) : a.holds ρ := by
  induction d with
  | hyp h => exact env _ h
  | absurd _ ih => exact (ih ρ env).elim
  | impI _ ih => exact fun ha => ih ρ (extendEnv ha env)
  | impE _ _ hf ha => exact hf ρ env (ha ρ env)
  | pair _ _ hl hr => exact ⟨hl ρ env, hr ρ env⟩
  | fst _ ih => exact (ih ρ env).1
  | snd _ ih => exact (ih ρ env).2
  | inl _ ih => exact Or.inl (ih ρ env)
  | inr _ ih => exact Or.inr (ih ρ env)
  | casesOr _ _ _ hs hl hr =>
    exact (hs ρ env).elim (fun a => hl ρ (extendEnv a env)) (fun b => hr ρ (extendEnv b env))
  | propI _ ih =>
    intro P
    apply ih (cons P ρ)
    apply mapEnv
    intro q hq
    exact (q.renameHolds some (cons P ρ) ρ (fun _ => Iff.rfl)).mpr (env q hq)
  | @propE _ _ b _ a ih =>
    apply (b.substHolds (cons a .var) ρ (cons (a.holds ρ) ρ) _).mpr
    · exact ih ρ env (a.holds ρ)
    · exact Option.rec Iff.rfl (fun _ => Iff.rfl)
  | valI _ ih => exact fun x => ih x ρ env
  | valE _ x ih => exact ih ρ env x
  | existsI x _ ih => exact ⟨x, ih ρ env⟩
  | existsE _ _ hw hb =>
    obtain ⟨x, h⟩ := hw ρ env
    exact hb x ρ (extendEnv h env)
  | refl => exact rfl
  | eqE _ _ _ he hx => exact (he ρ env) ▸ hx ρ env
  | ctor c a _ ih => exact .node c a (fun j => ih j ρ env)
  | switchProp _ _ hw hb =>
    obtain ⟨c, a, children⟩ := hw ρ env
    exact hb c a rfl ρ (extendEnv children env)

theorem closedSound {a : Formula.{u} 0} (d : Derives [] a) : a.holds Empty.elim :=
  sound d Empty.elim (fun _ h => nomatch h)

theorem consistent : ¬ Derives ([] : List (Formula.{u} 0)) .bot :=
  fun d => closedSound d

theorem churchConsistent : ¬ Derives ([] : List (Formula.{u} 0)) (.allProp (.var none)) :=
  fun d => closedSound d False

theorem emptySumConsistent {I : Type u} {σ : Signature.{u+1,u,u,u} I} {n : I}
    (excluded : ∀ c, Excluded σ n c) : ¬ Derives ([] : List (Formula.{u} 0)) (.atom (Evidence σ n)) :=
  fun d => emptyEvidence excluded (closedSound d)

end CCGo.Logic
