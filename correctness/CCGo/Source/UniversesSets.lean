namespace CCGo.Source.Universes

universe u v

-- A presented set has at most one element per index. Its presentation
-- may repeat equivalent elements and carries no order on the elements.
inductive Presented : Type (u + 1) where
  | sup (α : Type u) (element : α → Presented)

namespace Presented

def Bisimilar : Presented.{u} → Presented.{u} → Prop
  | .sup α f, .sup β g =>
    (∀ a : α, ∃ b : β, Bisimilar (f a) (g b)) ∧
    (∀ b : β, ∃ a : α, Bisimilar (f a) (g b))
termination_by structural a => a

theorem bisimRefl (x : Presented.{u}) : Bisimilar x x := by
  induction x with
  | sup α f ih => exact ⟨fun a => ⟨a, ih a⟩, fun a => ⟨a, ih a⟩⟩

theorem bisimSymm {x y : Presented.{u}} (h : Bisimilar x y) : Bisimilar y x := by
  induction x generalizing y with
  | sup α f ih =>
    cases y with
    | sup β g =>
      obtain ⟨forward, back⟩ := h
      exact ⟨fun b => let ⟨a, h⟩ := back b; ⟨a, ih a h⟩,
        fun a => let ⟨b, h⟩ := forward a; ⟨b, ih a h⟩⟩

theorem bisimTrans {x y z : Presented.{u}} (h : Bisimilar x y) (h' : Bisimilar y z) :
    Bisimilar x z := by
  induction x generalizing y z with
  | sup α f ih =>
    cases y with
    | sup β g =>
      cases z with
      | sup γ k =>
        obtain ⟨xy, yx⟩ := h
        obtain ⟨yz, zy⟩ := h'
        constructor
        · intro a
          obtain ⟨b, ab⟩ := xy a
          obtain ⟨c, bc⟩ := yz b
          exact ⟨c, ih a ab bc⟩
        · intro c
          obtain ⟨b, bc⟩ := zy c
          obtain ⟨a, ab⟩ := yx b
          exact ⟨a, ih a ab bc⟩

def bisimulation : Setoid Presented.{u} where
  r := Bisimilar
  iseqv := ⟨bisimRefl, bisimSymm, bisimTrans⟩

def Index : Presented.{u} → Type u
  | .sup α _ => α

def element : (x : Presented.{u}) → x.Index → Presented.{u}
  | .sup _ f => f

end Presented

-- Extensional sets live one Lean universe above their index types.
def Sets := Quotient Presented.bisimulation.{u}

namespace Sets

def mk (x : Presented.{u}) : Sets.{u} := Quotient.mk _ x

theorem mkEq {x y : Presented.{u}} : mk x = mk y ↔ x.Bisimilar y :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ Presented.bisimulation _ _ h⟩

private theorem reprExists (x : Sets.{u}) : ∃ p : Presented.{u}, mk p = x :=
  Quotient.ind (motive := fun q => ∃ p, mk p = q) (fun p => ⟨p, rfl⟩) x

noncomputable def repr (x : Sets.{u}) : Presented.{u} := (reprExists x).choose

theorem mkRepr (x : Sets.{u}) : mk x.repr = x := (reprExists x).choose_spec

def Mem (x y : Sets.{u}) : Prop :=
  Quotient.liftOn y (fun p => ∃ i, x = mk (p.element i)) (by
    intro a b h
    cases a with
    | sup α f =>
      cases b with
      | sup β g =>
        obtain ⟨forward, back⟩ := h
        apply propext
        constructor
        · rintro ⟨a, rfl⟩
          obtain ⟨b, h⟩ := forward a
          exact ⟨b, mkEq.mpr h⟩
        · rintro ⟨b, rfl⟩
          obtain ⟨a, h⟩ := back b
          exact ⟨a, (mkEq.mpr h).symm⟩)

theorem memMk {x : Sets.{u}} {y : Presented.{u}} :
    x.Mem (mk y) ↔ ∃ i, x = mk (y.element i) := Iff.rfl

theorem notMemSelf (x : Sets.{u}) : ¬ x.Mem x := by
  obtain ⟨p, rfl⟩ := reprExists x
  induction p with
  | sup α f ih =>
    intro h
    obtain ⟨i, e⟩ := memMk.mp h
    exact ih i (e ▸ h)

theorem memRepr {x y : Sets.{u}} : x.Mem y ↔ ∃ i, x = mk (y.repr.element i) := by
  conv => lhs; rw [← mkRepr y]
  exact memMk

theorem ext {x y : Sets.{u}} (h : ∀ z : Sets.{u}, z.Mem x ↔ z.Mem y) : x = y := by
  cases x using Quotient.ind with
  | _ x =>
    cases y using Quotient.ind with
    | _ y =>
      cases x with
      | sup α f =>
        cases y with
        | sup β g =>
          apply mkEq.mpr
          constructor
          · intro a
            have hf : (mk (f a)).Mem (mk (.sup α f)) := memMk.mpr ⟨a, rfl⟩
            obtain ⟨b, e⟩ := memMk.mp ((h (mk (f a))).mp hf)
            exact ⟨b, mkEq.mp e⟩
          · intro b
            have hg : (mk (g b)).Mem (mk (.sup β g)) := memMk.mpr ⟨b, rfl⟩
            obtain ⟨a, e⟩ := memMk.mp ((h (mk (g b))).mpr hg)
            exact ⟨a, mkEq.mp e.symm⟩

noncomputable def collect {α : Type u} (f : α → Sets.{u}) : Sets.{u} :=
  mk (.sup α fun i => (f i).repr)

theorem memCollect {α : Type u} {f : α → Sets.{u}} {x : Sets.{u}} :
    x.Mem (collect f) ↔ ∃ i, x = f i := by
  simp only [collect, memMk, Presented.element, mkRepr]
  exact Iff.rfl

def zero : Sets.{u} := mk (.sup PEmpty PEmpty.elim)

theorem memZero (x : Sets.{u}) : ¬ x.Mem zero := by
  rintro ⟨i, _⟩
  exact PEmpty.elim i

noncomputable def singleton (x : Sets.{u}) : Sets.{u} :=
  collect (fun _ : PUnit => x)

theorem memSingle {x a : Sets.{u}} : x.Mem (singleton a) ↔ x = a :=
  memCollect.trans ⟨fun ⟨_, h⟩ => h, fun h => ⟨PUnit.unit, h⟩⟩

noncomputable def double (a b : Sets.{u}) : Sets.{u} :=
  collect (fun i : ULift Bool => if i.down then a else b)

theorem memDouble {x a b : Sets.{u}} : x.Mem (double a b) ↔ x = a ∨ x = b := by
  rw [double, memCollect]
  constructor
  · rintro ⟨⟨i⟩, h⟩
    cases i with
    | false => exact Or.inr h
    | true => exact Or.inl h
  · rintro (h | h)
    · exact ⟨ULift.up true, h⟩
    · exact ⟨ULift.up false, h⟩

-- Kuratowski pairs represent an ordered pair using only unordered sets.
noncomputable def pair (a b : Sets.{u}) : Sets.{u} :=
  double (singleton a) (double a b)

theorem pairInj {a b c d : Sets.{u}} (h : pair a b = pair c d) :
    a = c ∧ b = d := by
  have left : (singleton a).Mem (pair c d) :=
    h ▸ memDouble.mpr (Or.inl rfl)
  have ac : a = c := by
    rcases memDouble.mp left with e | e
    · exact memSingle.mp (e ▸ memSingle.mpr rfl)
    · exact (memSingle.mp (e.symm ▸ memDouble.mpr (Or.inl rfl))).symm
  subst c
  have rightOperand {x y : Sets.{u}} (eq : pair a x = pair a y) : x = a ∨ x = y := by
    have hm : (double a x).Mem (pair a y) := eq ▸ memDouble.mpr (Or.inr rfl)
    rcases memDouble.mp hm with e | e
    · exact Or.inl (memSingle.mp (e ▸ memDouble.mpr (Or.inr rfl)))
    · exact memDouble.mp (e ▸ memDouble.mpr (Or.inr rfl))
  refine ⟨rfl, (rightOperand h).elim ?_ id⟩
  intro ba
  exact (rightOperand h.symm).elim (fun da => ba.trans da.symm) Eq.symm

theorem pairNeZero (a b : Sets.{u}) : pair a b ≠ zero := by
  intro h
  have member : (singleton a).Mem (pair a b) := memDouble.mpr (Or.inl rfl)
  exact memZero _ (h ▸ member)

noncomputable def select (a : Presented.{u}) (p : a.Index → Prop) : Sets.{u} :=
  mk (.sup {i : a.Index // p i} fun i => a.element i.val)

theorem memSelect {a : Presented.{u}} {p : a.Index → Prop} {x : Sets.{u}} :
    x.Mem (select a p) ↔ ∃ i, p i ∧ x = mk (a.element i) :=
  memMk.trans ⟨fun ⟨i, h⟩ => ⟨i.val, i.property, h⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩

noncomputable def sep (a : Sets.{u}) (p : Sets.{u} → Prop) : Sets.{u} :=
  select a.repr (fun i => p (mk (a.repr.element i)))

theorem memSep {x a : Sets.{u}} {p : Sets.{u} → Prop} :
    x.Mem (sep a p) ↔ x.Mem a ∧ p x := by
  rw [sep, memSelect, memRepr]
  constructor
  · rintro ⟨i, hp, rfl⟩
    exact ⟨⟨i, rfl⟩, hp⟩
  · rintro ⟨⟨i, rfl⟩, hp⟩
    exact ⟨i, hp, rfl⟩

noncomputable def power (a : Sets.{u}) : Sets.{u} :=
  collect (select a.repr)

theorem memPower {a b : Sets.{u}} :
    a.Mem (power b) ↔ ∀ x : Sets.{u}, x.Mem a → x.Mem b := by
  rw [power, memCollect]
  constructor
  · rintro ⟨p, rfl⟩ x hx
    obtain ⟨i, _, h⟩ := memSelect.mp hx
    exact memRepr.mpr ⟨i, h⟩
  · intro h
    refine ⟨fun i => (mk (b.repr.element i)).Mem a, ext fun x => ?_⟩
    rw [memSelect]
    constructor
    · intro hx
      obtain ⟨i, rfl⟩ := memRepr.mp (h x hx)
      exact ⟨i, hx, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi

noncomputable def indexedUnion (a : Sets.{u}) (f : Sets.{u} → Sets.{u}) : Sets.{u} :=
  let branch (i : a.repr.Index) := (f (mk (a.repr.element i))).repr
  mk (.sup (Sigma fun i => (branch i).Index) fun p => (branch p.1).element p.2)

theorem memUnion {z a : Sets.{u}} {f : Sets.{u} → Sets.{u}} :
    z.Mem (indexedUnion a f) ↔ ∃ x, x.Mem a ∧ z.Mem (f x) := by
  rw [indexedUnion, memMk]
  constructor
  · rintro ⟨⟨i, j⟩, h⟩
    exact ⟨_, memRepr.mpr ⟨i, rfl⟩, memRepr.mpr ⟨j, h⟩⟩
  · rintro ⟨x, hx, hz⟩
    obtain ⟨i, rfl⟩ := memRepr.mp hx
    obtain ⟨j, h⟩ := memRepr.mp hz
    exact ⟨⟨i, j⟩, h⟩

noncomputable def path : List Sets.{u} → Sets.{u}
  | [] => zero
  | x :: xs => pair x (path xs)

noncomputable def lists (a : Sets.{u}) : Sets.{u} :=
  collect (fun xs : List a.repr.Index => path (xs.map fun i => mk (a.repr.element i)))

theorem memLists {x a : Sets.{u}} :
    x.Mem (lists a) ↔ ∃ xs : List Sets.{u}, (∀ y ∈ xs, y.Mem a) ∧ x = path xs := by
  rw [lists, memCollect]
  constructor
  · rintro ⟨xs, rfl⟩
    refine ⟨_, fun y hm => ?_, rfl⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    exact memRepr.mpr ⟨i, rfl⟩
  · rintro ⟨xs, h, rfl⟩
    have represent : ∃ is : List a.repr.Index, xs = is.map (fun i => mk (a.repr.element i)) := by
      induction xs with
      | nil => exact ⟨[], rfl⟩
      | cons x xs ih =>
        obtain ⟨i, hi⟩ := memRepr.mp (h x (List.mem_cons_self ..))
        obtain ⟨is, hs⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
        exact ⟨i :: is, by simp only [List.map_cons, ← hi, ← hs]⟩
    obtain ⟨is, rfl⟩ := represent
    exact ⟨is, rfl⟩

theorem nilMem (a : Sets.{u}) : zero.Mem (lists a) :=
  memLists.mpr ⟨[], fun _ h => (List.not_mem_nil h).elim, rfl⟩

theorem consMem {a x xs : Sets.{u}} (hx : x.Mem a) (hs : xs.Mem (lists a)) :
    (pair x xs).Mem (lists a) := by
  obtain ⟨ys, h, rfl⟩ := memLists.mp hs
  exact memLists.mpr ⟨x :: ys, fun y hy => (List.mem_cons.mp hy).elim
    (fun e => e.symm ▸ hx) (h y), rfl⟩

end Sets
end CCGo.Source.Universes
