/- An indexed constructor has a telescope of nonrecursive fields (its
   payload), an output index, and a family of recursive children. A child
   may be selected by a field name or a function argument. -/
namespace CCGo.Inductive

universe i t p k m

-- The three field universes may be chosen independently for an instance.
set_option linter.checkUnivs false in
structure Signature (I : Sort i) where
  Tag : Type t
  Payload : Tag → Type p
  result : (c : Tag) → Payload c → I
  Child : (c : Tag) → Payload c → Type k
  childIndex : (c : Tag) → (a : Payload c) → Child c a → I

-- Parameters of an inductive declaration are fixed before choosing σ.
inductive Data {I : Sort i} (σ : Signature.{i,t,p,k} I) : I → Type (max t p k) where
  | node (c : σ.Tag) (a : σ.Payload c)
      (children : (j : σ.Child c a) → Data σ (σ.childIndex c a j)) : Data σ (σ.result c a)

inductive Evidence {I : Sort i} (σ : Signature.{i,t,p,k} I) : I → Prop where
  | node (c : σ.Tag) (a : σ.Payload c)
      (children : (j : σ.Child c a) → Evidence σ (σ.childIndex c a j)) :
      Evidence σ (σ.result c a)

variable {I : Sort i} {σ : Signature.{i,t,p,k} I}

-- The induction hypotheses come from the children stored by this constructor.
noncomputable def dataRec (M : (n : I) → Data σ n → Sort m)
    (step : ∀ c a children, ((j : σ.Child c a) → M _ (children j)) →
      M _ (.node c a children)) {n} (x : Data σ n) : M n x :=
  Data.rec (motive := M) step x

theorem dataIota (M : (n : I) → Data σ n → Sort m)
    (step : ∀ c a children, ((j : σ.Child c a) → M _ (children j)) →
      M _ (.node c a children)) (c a children) :
    dataRec M step (.node c a children) =
      step c a children (fun j => dataRec M step (children j)) := rfl

theorem propRec (M : (n : I) → Evidence σ n → Prop)
    (step : ∀ c a children, ((j : σ.Child c a) → M _ (children j)) →
      M _ (.node c a children)) {n} (x : Evidence σ n) : M n x :=
  Evidence.rec (motive := fun {n} x => M n x) step x

-- An omitted constructor must be disjoint even after its fields are chosen.
-- This condition can conservatively keep constructors with impossible children.
def Excluded (σ : Signature I) (target : I) (c : σ.Tag) : Prop :=
  ∀ a : σ.Payload c, σ.result c a ≠ target

-- To distinguish open indices by a constructor or a field, give a Boolean
-- observation whose outcomes differ under every closing substitution.
structure Distinguishes {Γ : Sort i} {A : Γ → Sort p} (x y : ∀ ρ, A ρ) where
  observe : ∀ ρ, A ρ → Bool
  left : ∀ ρ, observe ρ (x ρ) = false
  right : ∀ ρ, observe ρ (y ρ) = true

theorem Distinguishes.apart {Γ : Sort i} {A : Γ → Sort p} {x y : ∀ ρ, A ρ}
    (d : Distinguishes x y) (ρ : Γ) : x ρ ≠ y ρ := by
  intro h
  exact Bool.false_ne_true ((d.left ρ).symm.trans ((congrArg (d.observe ρ) h).trans (d.right ρ)))

theorem excludeByObservation (c : σ.Tag) (n : I)
    (d : Distinguishes (σ.result c) (fun _ => n)) : Excluded σ n c := d.apart

theorem emptyEvidence {n : I} (excluded : ∀ c, Excluded σ n c) (w : Evidence σ n) : False := by
  cases w with
  | node c a _ => exact excluded c a rfl

theorem emptyData {n : I} (excluded : ∀ c, Excluded σ n c) (x : Data σ n) : False := by
  cases x with
  | node c a _ => exact excluded c a rfl

-- At a fixed index, the caller may omit a case or supply its branch. The
-- equality in a retained branch transports its result to the target fiber.
def switchAt {n : I} (M : Data σ n → Sort m)
    (branches : ∀ c, Excluded σ n c ⊕'
      (∀ a children (e : σ.result c a = n), M (e ▸ Data.node c a children)))
    (x : Data σ n) : M x := by
  cases x with
  | node c a children =>
    cases branches c with
    | inl excluded => exact (excluded a rfl).elim
    | inr branch => exact branch a children rfl

-- Large elimination for an empty proposition or one constructor carrying
-- only proof fields can be interpreted directly in every result sort.
inductive ProofRecord (P : Prop) : Prop where
  | intro : P → ProofRecord P

def singletonRec {P : Prop} (M : ProofRecord P → Sort m)
    (branch : (p : P) → M (.intro p)) (x : ProofRecord P) : M x :=
  match x with | .intro p => branch p

-- Data copied directly into an index is already available to the motive.
-- The constructor's additional fields must still be proofs.
inductive IndexedSingleton {A : Sort i} (P : A → Prop) : A → Prop where
  | intro (a : A) (p : P a) : IndexedSingleton P a

def indexedSingletonRec {A : Sort i} {P : A → Prop} (M : (a : A) → IndexedSingleton P a → Sort m)
    (branch : ∀ a p, M a (.intro a p)) {a : A} (x : IndexedSingleton P a) : M a x :=
  match x with | .intro _ p => branch _ p

def emptyRec (M : False → Sort m) (x : False) : M x := nomatch x

end CCGo.Inductive
