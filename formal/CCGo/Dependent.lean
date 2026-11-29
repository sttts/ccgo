/- A model of the dependent judgments. A context is interpreted by the type
   of its environments. A type in context is a family over those environments,
   and a term is a section of its family. -/
namespace CCGo.Dependent

universe u v w

abbrev Ty (Γ : Sort u) := Γ → Sort v
abbrev Tm {Γ : Sort u} (A : Ty.{u,v} Γ) := (ρ : Γ) → A ρ

abbrev empty := Unit
abbrev ext {Γ : Sort u} (A : Ty Γ) := (ρ : Γ) ×' A ρ
def base {Γ : Sort u} {A : Ty Γ} (ρ : ext A) : Γ := ρ.1
def last {Γ : Sort u} {A : Ty Γ} (ρ : ext A) : A ρ.1 := ρ.2

-- Pull a type or a term back along a simultaneous substitution.
def subTy {Γ : Sort u} {Δ : Sort v} (A : Ty Γ) (σ : Δ → Γ) : Ty Δ :=
  fun δ => A (σ δ)
def subTm {Γ : Sort u} {Δ : Sort v} {A : Ty Γ} (t : Tm A) (σ : Δ → Γ) :
    Tm (subTy A σ) := fun δ => t (σ δ)
def extend {Γ : Sort u} {Δ : Sort v} {A : Ty Γ} (σ : Δ → Γ) (t : Tm (subTy A σ)) :
    Δ → ext A := fun δ => ⟨σ δ, t δ⟩

theorem subComp {Γ : Sort u} {Δ : Sort v} {Θ : Sort w} {A : Ty Γ} (t : Tm A)
    (σ : Δ → Γ) (τ : Θ → Δ) (θ : Θ) :
    subTm (subTm t σ) τ θ = subTm t (fun x => σ (τ x)) θ := rfl

-- Sort 0 interprets Prop and Sort (u+1) interprets Type u.
def sortTy (Γ : Sort u) : Ty.{u,v+1} Γ := fun _ => Sort v
def piTy {Γ : Sort u} (A : Ty.{u,v} Γ) (B : Ty.{_,w} (ext A)) :
    Ty.{u,imax v w} Γ := fun ρ => (a : A ρ) → B ⟨ρ, a⟩
def lam {Γ : Sort u} {A : Ty Γ} {B : Ty (ext A)} (body : Tm B) : Tm (piTy A B) :=
  fun ρ a => body ⟨ρ, a⟩
def app {Γ : Sort u} {A : Ty Γ} {B : Ty (ext A)} (f : Tm (piTy A B)) (a : Tm A) :
    Tm (subTy B (extend id a)) := fun ρ => f ρ (a ρ)

theorem beta {Γ : Sort u} {A : Ty Γ} {B : Ty (ext A)} (body : Tm B) (a : Tm A)
    (ρ : Γ) : app (B := B) (lam body) a ρ = subTm body (extend id a) ρ := rfl

def letTm {Γ : Sort u} {A : Ty Γ} {B : Ty (ext A)} (value : Tm A) (body : Tm B) :
    Tm (subTy B (extend id value)) := subTm body (extend id value)

theorem zeta {Γ : Sort u} {A : Ty Γ} {B : Ty (ext A)} (a : Tm A) (body : Tm B) (ρ : Γ) :
    letTm a body ρ = body ⟨ρ, a ρ⟩ := rfl

-- A data record may retain both fields. A proposition with a data witness
-- instead admits existential elimination with a propositional result.
def recordTy {Γ : Sort u} (A : Ty Γ) (B : Ty (ext A)) : Ty Γ :=
  fun ρ => (a : A ρ) ×' B ⟨ρ, a⟩
def record {Γ : Sort u} {A : Ty Γ} {B : Ty (ext A)} (a : Tm A)
    (b : Tm (subTy B (extend id a))) : Tm (recordTy A B) := fun ρ => ⟨a ρ, b ρ⟩
theorem fieldIota {Γ : Sort u} {A : Ty Γ} {B : Ty (ext A)} (a : Tm A)
    (b : Tm (subTy B (extend id a))) (ρ : Γ) : (record (B := B) a b ρ).2 = b ρ := rfl

def witnessTy {Γ : Sort u} (A : Ty Γ) (B : ext A → Prop) : Γ → Prop :=
  fun ρ => ∃ a : A ρ, B ⟨ρ, a⟩

-- Definitional conversion in the interpretation uses Lean conversion.
-- Transport along a proved equality is the separate ccgo Equal eliminator.
def transport {A : Sort u} (P : A → Sort v) {x y : A} (e : x = y) (t : P x) : P y :=
  e ▸ t
theorem eqIota {A : Sort u} (P : A → Sort v) (x : A) (t : P x) :
    transport P (rfl : x = x) t = t := rfl
theorem proofIrrelevance (P : Prop) (p q : P) : p = q := rfl

theorem noClosedEmpty (p : Tm (fun _ : empty => False)) : False := p ()

end CCGo.Dependent
