import CCGo.Source.Semantics

namespace CCGo.Source

-- The assumptions are about sets only. Indexed union is union after
-- replacement. Ordered pairs can be Kuratowski pairs. U is a countable
-- sequence of transitive Grothendieck universes, each a member of the next.
structure SetHierarchy (V : Type u) where
  mem : V → V → Prop
  ext : ∀ {a b}, (∀ x, mem x a ↔ mem x b) → a = b
  zero : V
  memZero : ∀ x, ¬ mem x zero
  singleton : V → V
  memSingle : ∀ {x a}, mem x (singleton a) ↔ x = a
  pair : V → V → V
  pairInj : ∀ {a b c d}, pair a b = pair c d → a = c ∧ b = d
  power : V → V
  memPower : ∀ {a b}, mem a (power b) ↔ ∀ x, mem x a → mem x b
  sep : V → (V → Prop) → V
  memSep : ∀ {x a p}, mem x (sep a p) ↔ mem x a ∧ p x
  union : V → (V → V) → V
  memUnion : ∀ {z a f}, mem z (union a f) ↔ ∃ x, mem x a ∧ mem z (f x)
  U : Nat → V
  next : ∀ i, mem (U i) (U (i+1))
  transitive : ∀ {i x a}, mem a (U i) → mem x a → mem x (U i)
  smallZero : ∀ i, mem zero (U i)
  smallSingle : ∀ {i x}, mem x (U i) → mem (singleton x) (U i)
  smallPair : ∀ {i x y}, mem x (U i) → mem y (U i) → mem (pair x y) (U i)
  smallPower : ∀ {i a}, mem a (U i) → mem (power a) (U i)
  smallUnion : ∀ {i a f}, mem a (U i) → (∀ x, mem x a → mem (f x) (U i)) →
    mem (union a f) (U i)

namespace SetHierarchy
variable {V : Type u} (S : SetHierarchy V)

def propSort := S.power (S.singleton S.zero)

def sort : Nat → V
  | 0 => S.propSort
  | i+1 => S.U i

theorem sortMem (i : Nat) : S.mem (S.sort i) (S.sort (i+1)) := by
  cases i with
  | zero => exact S.smallPower (S.smallSingle (S.smallZero 0))
  | succ i => exact S.next i

theorem proofZero (hp : S.mem p S.propSort) (ht : S.mem t p) : t = S.zero :=
  S.memSingle.mp (S.memPower.mp hp t ht)

-- Encode a function by pairs (x,z) for z in its value at x. In particular
-- any function returning the unique proof (the empty set) has empty trace.
def trace (a : V) (f : V → V) : V :=
  S.union a (fun x => S.union (f x) (fun z => S.singleton (S.pair x z)))

theorem memTrace {a f w} : S.mem w (S.trace a f) ↔
    ∃ x, S.mem x a ∧ ∃ z, S.mem z (f x) ∧ w = S.pair x z := by
  simp only [trace, S.memUnion, S.memSingle]

noncomputable def second (p : V) : V := open Classical in
  if h : ∃ z, ∃ x, p = S.pair x z then h.choose else S.zero

theorem secondPair (x z : V) : S.second (S.pair x z) = z := by
  have h : ∃ w, ∃ y, S.pair x z = S.pair y w := ⟨z, x, rfl⟩
  obtain ⟨y, hy⟩ := h.choose_spec
  exact (dif_pos h).trans (S.pairInj hy).2.symm

noncomputable def applyGraph (g x : V) : V := open Classical in
  S.union g (fun p => if p = S.pair x (S.second p) then S.singleton (S.second p) else S.zero)

theorem memApply {g x z} : S.mem z (S.applyGraph g x) ↔ S.mem (S.pair x z) g := by
  classical
  rw [applyGraph, S.memUnion]
  constructor
  · rintro ⟨p, hp, hz⟩
    split at hz
    next e => exact (S.memSingle.mp hz).symm ▸ e ▸ hp
    next => exact (S.memZero _ hz).elim
  · intro hp
    exact ⟨S.pair x z, hp, by simp [S.secondPair, S.memSingle]⟩

theorem beta {a f x} (hx : S.mem x a) : S.applyGraph (S.trace a f) x = f x := by
  apply S.ext
  intro z
  rw [S.memApply, S.memTrace]
  constructor
  · rintro ⟨y, _, w, hw, h⟩
    obtain ⟨rfl, rfl⟩ := S.pairInj h
    exact hw
  · exact fun hz => ⟨x, hx, z, hz, rfl⟩

theorem traceExt {a f g} (h : ∀ x, S.mem x a → f x = g x) : S.trace a f = S.trace a g := by
  apply S.ext
  intro p
  rw [S.memTrace, S.memTrace]
  constructor
  · rintro ⟨x, hx, z, hz, e⟩
    exact ⟨x, hx, z, h x hx ▸ hz, e⟩
  · rintro ⟨x, hx, z, hz, e⟩
    exact ⟨x, hx, z, (h x hx).symm ▸ hz, e⟩

-- Every possible graph lies inside the trace of the union of each fiber.
def support (a : V) (b : V → V) := S.trace a (fun x => S.union (b x) id)

noncomputable def product (a : V) (b : V → V) : V :=
  S.sep (S.power (S.support a b)) (fun g => ∀ x, S.mem x a → S.mem (S.applyGraph g x) (b x))

theorem lamMem {a f b} (h : ∀ x, S.mem x a → S.mem (f x) (b x)) :
    S.mem (S.trace a f) (S.product a b) := by
  apply S.memSep.mpr
  constructor
  · apply S.memPower.mpr
    intro p hp
    obtain ⟨x, hx, z, hz, e⟩ := S.memTrace.mp hp
    exact S.memTrace.mpr ⟨x, hx, z, S.memUnion.mpr ⟨f x, h x hx, hz⟩, e⟩
  · intro x hx
    rw [S.beta hx]
    exact h x hx

theorem productExt {a b c} (h : ∀ x, S.mem x a → b x = c x) :
    S.product a b = S.product a c := by
  have hs : S.support a b = S.support a c :=
    S.traceExt (fun x hx => congrArg (fun y => S.union y id) (h x hx))
  apply S.ext
  intro g
  simp only [product, S.memSep, hs]
  exact and_congr_right (fun _ => ⟨fun f x hx => h x hx ▸ f x hx,
    fun f x hx => (h x hx).symm ▸ f x hx⟩)

theorem propProduct {a b} (h : ∀ x, S.mem x a → S.mem (b x) S.propSort) :
    S.mem (S.product a b) S.propSort := by
  apply S.memPower.mpr
  intro g hg
  apply S.memSingle.mpr
  apply S.ext
  intro p
  constructor
  · intro hp
    have hs := S.memPower.mp (S.memSep.mp hg).1 p hp
    obtain ⟨x, hx, z, hz, _⟩ := S.memTrace.mp hs
    obtain ⟨y, hy, hz⟩ := S.memUnion.mp hz
    exact (S.memZero z (S.proofZero (h x hx) hy ▸ hz)).elim
  · intro hp
    exact (S.memZero p hp).elim

theorem smallProduct {i a b} (ha : S.mem a (S.U i)) (hb : ∀ x, S.mem x a → S.mem (b x) (S.U i)) :
    S.mem (S.product a b) (S.U i) := by
  have hs : S.mem (S.support a b) (S.U i) := by
    apply S.smallUnion ha
    intro x hx
    have hbx := hb x hx
    have hu : S.mem (S.union (b x) id) (S.U i) :=
      S.smallUnion hbx (fun _ hy => S.transitive hbx hy)
    exact S.smallUnion hu (fun _ hz => S.smallSingle (S.smallPair (S.transitive ha hx) (S.transitive hu hz)))
  apply S.transitive (S.smallPower (S.smallPower hs))
  exact S.memPower.mpr (fun _ hz => (S.memSep.mp hz).1)

theorem liftSmall {x i j} (h : S.mem x (S.U i)) (ij : i ≤ j) : S.mem x (S.U j) := by
  induction ij with
  | refl => exact h
  | step _ ih => exact S.transitive (S.next _) ih

theorem piMem {a b i j} (ha : S.mem a (S.sort i)) (hb : ∀ x, S.mem x a → S.mem (b x) (S.sort j)) :
    S.mem (S.product a b) (S.sort (piLevel i j)) := by
  cases j with
  | zero => exact S.propProduct hb
  | succ j =>
    cases i with
    | zero =>
      exact S.smallProduct (S.liftSmall (S.transitive (S.sortMem 0) ha) (Nat.zero_le j)) hb
    | succ i =>
      simp only [piLevel, Nat.succ_ne_zero, if_false, Nat.succ_max_succ, sort]
      exact S.smallProduct (S.liftSmall ha (Nat.le_max_left ..))
        (fun x hx => S.liftSmall (hb x hx) (Nat.le_max_right ..))

noncomputable def model : Model V where
  mem := S.mem
  sort := S.sort
  pi := S.product
  lam := S.trace
  app := S.applyGraph
  sortMem := S.sortMem
  piMem := S.piMem
  lamMem := S.lamMem
  appMem := fun hf hx => (S.memSep.mp hf).2 _ hx
  beta := S.beta
  piExt := S.productExt
  lamExt := S.traceExt
  irrelevant := fun hp ht hv => (S.proofZero hp ht).trans (S.proofZero hp hv).symm
  empty := S.zero
  emptyProp := S.memPower.mpr (fun x h => (S.memZero x h).elim)
  noMember := S.memZero

include S in
theorem consistent (t : Term Empty) : ¬ Typing nil t churchFalse := S.model.noClosedChurchFalse t

end SetHierarchy
end CCGo.Source
