import CCGo.Source.Sets

namespace CCGo.Source

-- Lists bound the paths in a constructor tree. In a hierarchy with infinity,
-- finite lists over a small set form a small set. Empty and cons use the
-- empty set and ordered pairs respectively.
structure TreeHierarchy (V : Type u) extends SetHierarchy V where
  pairNeZero : ∀ x y, pair x y ≠ zero
  lists : V → V
  nilMem : ∀ a, mem zero (lists a)
  consMem : ∀ {a x xs}, mem x a → mem xs (lists a) → mem (pair x xs) (lists a)
  listsSmall : ∀ {a i}, mem a (U i) → mem (lists a) (U i)

namespace TreeHierarchy
variable {V : Type u} (S : TreeHierarchy V)

abbrev Member (a : V) := {x : V // S.mem x a}

def path : List V → V
  | [] => S.zero
  | x :: xs => S.pair x (path xs)

theorem pathInj {xs ys : List V} (eq : S.path xs = S.path ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => exact (S.pairNeZero _ _ eq.symm).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact (S.pairNeZero _ _ eq).elim
    | cons y ys =>
      obtain ⟨rfl, tail⟩ := S.pairInj eq
      exact congrArg (List.cons x) (ih tail)

-- Shapes include the constructor tag and its nonrecursive fields. B a is the
-- set of child positions. Recursion occurs only at those stored positions.
inductive Tree (A : V) (B : V → V) : Type u where
  | node (a : S.Member A) (kids : S.Member (B a.val) → Tree A B)

namespace Tree
variable {S : TreeHierarchy V} {A : V} {B : V → V}

def root : S.Tree A B → V
  | .node a _ => a.val

noncomputable def look (t : S.Tree A B) (p : List V) : Option V := open Classical in
  match t, p with
  | .node a _, [] => some a.val
  | .node a kids, j :: js =>
    if h : S.mem j (B a.val) then (kids ⟨j,h⟩).look js else none

theorem ext {t u : S.Tree A B} (h : ∀ p, t.look p = u.look p) : t = u := by
  classical
  induction t generalizing u with
  | node a kids ih =>
    cases u with
    | node b other =>
      have same : a = b := Subtype.ext (Option.some.inj (h []))
      subst b
      congr 1
      funext j
      apply ih j
      intro path
      simpa only [look, dif_pos j.property] using h (j.val :: path)

-- Validity records the indices of recursive children, independently of the
-- tree's representation as a set.
def Valid (out : V → V) (next : V → V → V) : S.Tree A B → Prop
  | .node a kids => ∀ j, out (kids j).root = next a.val j.val ∧ (kids j).Valid out next

end Tree

variable {A : V} {B : V → V}

def bound (A : V) (B : V → V) : V :=
  S.union (S.lists (S.union A B)) (fun p => S.union A (fun a => S.singleton (S.pair p a)))

theorem lookBound (t : S.Tree A B) {xs : List V} (h : t.look xs = some a) :
    S.mem (S.path xs) (S.lists (S.union A B)) ∧ S.mem a A := by
  classical
  induction xs generalizing t with
  | nil =>
    cases t with
    | node tag _ => exact ⟨S.nilMem _, Option.some.inj h ▸ tag.property⟩
  | cons j js ih =>
    cases t with
    | node tag kids =>
      by_cases hj : S.mem j (B tag.val)
      · have rest := ih (kids ⟨j,hj⟩) (by simpa only [Tree.look, dif_pos hj] using h)
        exact ⟨S.consMem (S.memUnion.mpr ⟨tag.val, tag.property, hj⟩) rest.1, rest.2⟩
      · simp [Tree.look, hj] at h

noncomputable def code (t : S.Tree A B) : V :=
  S.sep (S.bound A B) (fun p => ∃ xs a, t.look xs = some a ∧ p = S.pair (S.path xs) a)

theorem observe {t : S.Tree A B} {xs : List V} :
    S.mem (S.pair (S.path xs) a) (S.code t) ↔ t.look xs = some a := by
  constructor
  · intro h
    obtain ⟨p, b, hb, eq⟩ := (S.memSep.mp h).2
    obtain ⟨he, rfl⟩ := S.pairInj eq
    exact S.pathInj he ▸ hb
  · intro h
    obtain ⟨hp, ha⟩ := S.lookBound t h
    exact S.memSep.mpr ⟨S.memUnion.mpr ⟨_, hp, S.memUnion.mpr ⟨a, ha, S.memSingle.mpr rfl⟩⟩,
      xs, a, h, rfl⟩

theorem codeInj {t u : S.Tree A B} (h : S.code t = S.code u) : t = u := by
  apply Tree.ext
  intro xs
  cases ht : t.look xs with
  | some a => exact (S.observe.mp (h ▸ S.observe.mpr ht)).symm
  | none =>
    cases hu : u.look xs with
    | none => rfl
    | some a =>
      have eq : t.look xs = some a := S.observe.mp (h.symm ▸ S.observe.mpr hu)
      rw [ht] at eq
      contradiction

noncomputable def family (A : V) (B out : V → V) (next : V → V → V) (i : V) : V :=
  S.sep (S.power (S.bound A B)) (fun x =>
    ∃ t : S.Tree A B, t.Valid out next ∧ out t.root = i ∧ x = S.code t)

theorem member {out : V → V} {next} {x i} : S.mem x (S.family A B out next i) ↔
    ∃ t : S.Tree A B, t.Valid out next ∧ out t.root = i ∧ x = S.code t := by
  constructor
  · exact fun h => (S.memSep.mp h).2
  · rintro ⟨t, hv, hi, rfl⟩
    exact S.memSep.mpr ⟨S.memPower.mpr (fun _ h => (S.memSep.mp h).1), t, hv, hi, rfl⟩

theorem familySmall {k} (ha : S.mem A (S.U k)) (hb : ∀ x, S.mem x A → S.mem (B x) (S.U k))
    (out next i) : S.mem (S.family A B out next i) (S.U k) := by
  have paths := S.listsSmall (S.smallUnion ha hb)
  have boundSmall : S.mem (S.bound A B) (S.U k) :=
    S.smallUnion paths (fun _ hp => S.smallUnion ha (fun _ hx =>
      S.smallSingle (S.smallPair (S.transitive paths hp) (S.transitive ha hx))))
  apply S.transitive (S.smallPower (S.smallPower boundSmall))
  exact S.memPower.mpr (fun _ h => (S.memSep.mp h).1)

end TreeHierarchy
end CCGo.Source
