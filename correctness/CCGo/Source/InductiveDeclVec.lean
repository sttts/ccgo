import CCGo.Source.InductiveDeclTyping
import CCGo.Source.InductiveDeclRealize

namespace CCGo.Source.InductiveDeclExamples.Vec
open Term

-- A vector specialization sees the element type, natural numbers and the
-- tags/fields encoder as earlier constants.
inductive Names where
  | element | nat | shape | positions | length | result

def ctx : Ctx Names
  | .element | .nat | .shape => .sort 1
  | .positions => .pi (.var .shape) (.sort 1)
  | .length | .result => .pi (.var .shape) (.var (some .nat))

def decl : InductiveDecl Names where
  kind := .data 0
  indexLevel := 1
  shapeLevel := 0
  shapeSort := 1
  positionSort := 1
  indices := .var Names.nat
  shapes := .var Names.shape
  positions := .app (.var (some Names.positions)) (.var none)
  result := .app (.var (some Names.result)) (.var none)
  next := .app (.var (some (some Names.length))) (.var (some none))

theorem wf : decl.WF ctx where
  size := by
    intro k eq
    cases eq
    rfl
  shapesSmall := Nat.le_refl _
  positionsSmall := Nat.le_refl _
  indices := .var Names.nat
  shapes := .var Names.shape
  positions := by
    let Γ := bind ctx decl.shapes
    have h : Typing Γ (.var (some Names.positions)) (.pi (.var (some Names.shape)) (.sort 1)) :=
      .var (some Names.positions)
    exact .app h (.var none)
  result := by
    let Γ := bind ctx decl.shapes
    have h : Typing Γ (.var (some Names.result))
        (.pi (.var (some Names.shape)) (.var (some (some Names.nat)))) :=
      .var (some Names.result)
    exact .app h (.var none)
  next := by
    let Γ := bind (bind ctx decl.shapes) decl.positions
    have h : Typing Γ (.var (some (some Names.length)))
        (.pi (.var (some (some Names.shape))) (.var (some (some (some Names.nat))))) :=
      .var (some (some Names.length))
    exact .app h (.var (some none))

theorem admissible (u : Nat) : decl.Admissible ctx u := ⟨wf, trivial⟩

variable {V : Type u} (S : TreeHierarchy V)

-- Unary naturals are lists of zeros. Nil is the zero shape, and a Cons
-- shape encodes the tail's length and the head via an ordered pair.
def natRep (n : Nat) : V := S.path (List.replicate n S.zero)
def natSet : V := S.sep (S.lists (S.singleton S.zero)) (fun x => ∃ n, x = natRep S n)
def succ (n : V) : V := S.pair S.zero n

theorem natRepInj {n m : Nat} (h : natRep S n = natRep S m) : n = m := by
  simpa only [List.length_replicate] using congrArg List.length (S.pathInj h)

private theorem natRepBound (n : Nat) : S.mem (natRep S n) (S.lists (S.singleton S.zero)) := by
  induction n with
  | zero => exact S.nilMem _
  | succ n ih => exact S.consMem (S.memSingle.mpr rfl) ih

theorem memNatSet : S.mem x (natSet S) ↔ ∃ n, x = natRep S n :=
  ⟨fun h => (S.memSep.mp h).2, fun ⟨n, e⟩ => S.memSep.mpr ⟨e ▸ natRepBound S n, n, e⟩⟩

private theorem natSmall : S.mem (natSet S) (S.U 0) := by
  apply S.transitive (S.smallPower (S.listsSmall (S.smallSingle (S.smallZero 0))))
  exact S.memPower.mpr (fun _ h => (S.memSep.mp h).1)

private theorem zeroMem : S.mem S.zero (natSet S) := (memNatSet S).mpr ⟨0, rfl⟩
private theorem succMem (hn : S.mem n (natSet S)) : S.mem (succ S n) (natSet S) :=
  let ⟨m, e⟩ := (memNatSet S).mp hn
  (memNatSet S).mpr ⟨m + 1, congrArg (succ S) e⟩

private def consShapes (A : V) : V :=
  S.union (natSet S) (fun n => S.union A (fun a => S.singleton (S.pair n a)))

private noncomputable def shapes (A : V) : V := open Classical in
  S.union S.propSort (fun tag => if tag = S.zero then S.singleton S.zero else consShapes S A)

private theorem nilShape (A : V) : S.mem S.zero (shapes S A) := by
  classical
  apply S.memUnion.mpr
  refine ⟨S.zero, (S.model.emptyProp : _), ?_⟩
  rw [if_pos rfl]
  exact S.memSingle.mpr rfl

private theorem consShape (hn : S.mem n (natSet S)) (ha : S.mem a A) :
    S.mem (S.pair n a) (shapes S A) := by
  classical
  have nonzero : S.singleton S.zero ≠ S.zero := fun e =>
    S.memZero _ (e ▸ S.memSingle.mpr rfl)
  apply S.memUnion.mpr
  refine ⟨S.singleton S.zero, S.memPower.mpr (fun _ h => h), ?_⟩
  rw [if_neg nonzero]
  exact S.memUnion.mpr ⟨n, hn, S.memUnion.mpr ⟨a, ha, S.memSingle.mpr rfl⟩⟩

private theorem smallShapes (hA : S.mem A (S.U 0)) : S.mem (shapes S A) (S.U 0) := by
  classical
  have hNat := natSmall S
  apply S.smallUnion (S.sortMem 0)
  intro t _
  split
  · exact S.smallSingle (S.smallZero 0)
  · exact S.smallUnion hNat (fun _ hn => S.smallUnion hA (fun _ ha =>
      S.smallSingle (S.smallPair (S.transitive hNat hn) (S.transitive hA ha))))

private noncomputable def positions (a : V) : V := open Classical in
  if a = S.zero then S.zero else S.singleton S.zero

private noncomputable def length (A x : V) : V := open Classical in
  if h : ∃ n, S.mem n (natSet S) ∧ ∃ a, S.mem a A ∧ x = S.pair n a then h.choose else S.zero

private theorem lengthMem (A x : V) : S.mem (length S A x) (natSet S) := by
  classical
  unfold length
  split
  next h => exact h.choose_spec.1
  next => exact zeroMem S

private theorem consLength (hn : S.mem n (natSet S)) (ha : S.mem a A) :
    length S A (S.pair n a) = n := by
  classical
  let h : ∃ n', S.mem n' (natSet S) ∧ ∃ a', S.mem a' A ∧ S.pair n a = S.pair n' a' :=
    ⟨n, hn, a, ha, rfl⟩
  obtain ⟨a', _, e⟩ := h.choose_spec.2
  rw [length, dif_pos h]
  exact (S.pairInj e).1.symm

private noncomputable def result (A x : V) : V := open Classical in
  if x = S.zero then S.zero else succ S (length S A x)

noncomputable def env (A : V) : Names → V
  | .element => A
  | .nat => natSet S
  | .shape => shapes S A
  | .positions => S.trace (shapes S A) (positions S)
  | .length => S.trace (shapes S A) (length S A)
  | .result => S.trace (shapes S A) (result S A)

theorem fits (hA : S.mem A (S.U 0)) : S.model.Fits ctx (env S A) := by
  classical
  intro n
  cases n with
  | element => exact hA
  | nat => exact natSmall S
  | shape => exact smallShapes S hA
  | positions =>
    apply S.lamMem
    intro a _
    unfold positions
    split
    · exact S.smallZero 0
    · exact S.smallSingle (S.smallZero 0)
  | length => exact S.lamMem (fun a _ => lengthMem S A a)
  | result =>
    apply S.lamMem
    intro a _
    unfold result
    split
    · exact zeroMem S
    · exact succMem S (lengthMem S A a)

noncomputable abbrev signature (A : V) := decl.signature S.model (env S A)

private theorem evalPositions (h : S.mem a (shapes S A)) :
    (signature S A).children a = positions S a := S.beta h

private theorem evalLength (h : S.mem a (shapes S A)) :
    (signature S A).next a j = length S A a := S.beta h

private theorem evalResult (h : S.mem a (shapes S A)) :
    (signature S A).result a = result S A a := S.beta h

theorem nilResult (A : V) : (signature S A).result S.zero = S.zero := by
  classical
  rw [evalResult S (nilShape S A), result, if_pos rfl]

theorem consResult (hn : S.mem n (natSet S)) (ha : S.mem a A) :
    (signature S A).result (S.pair n a) = succ S n := by
  classical
  rw [evalResult S (consShape S hn ha), result, if_neg (S.pairNeZero n a), consLength S hn ha]

theorem shapeCases (hx : S.mem x (signature S A).shapes) :
    x = S.zero ∨ ∃ n a, S.mem n (natSet S) ∧ S.mem a A ∧ x = S.pair n a := by
  classical
  have h : S.mem x (shapes S A) := hx
  obtain ⟨tag, _, h⟩ := S.memUnion.mp h
  by_cases e : tag = S.zero
  · rw [if_pos e] at h
    exact Or.inl (S.memSingle.mp h)
  · rw [if_neg e] at h
    obtain ⟨n, hn, h⟩ := S.memUnion.mp h
    obtain ⟨a, ha, h⟩ := S.memUnion.mp h
    exact Or.inr ⟨n, a, hn, ha, S.memSingle.mp h⟩

theorem consPosition (hn : S.mem n (natSet S)) (ha : S.mem a A) :
    S.mem j ((signature S A).children (S.pair n a)) ↔ j = S.zero := by
  classical
  rw [evalPositions S (consShape S hn ha), positions, if_neg (S.pairNeZero n a)]
  exact S.memSingle

theorem nilAt (A : V) : ∃ v, S.mem v (S.Fiber (signature S A) S.zero) := by
  classical
  let σ := signature S A
  have hArgs : ∃ g, S.Args σ S.zero g := by
    refine ⟨S.tabulate (fun _ : S.Member (σ.children S.zero) => S.zero),
      nilShape S A, S.tabulateMem _ (fun j => ?_)⟩
    obtain ⟨position, hj⟩ := j
    change S.mem position ((signature S A).children S.zero) at hj
    rw [evalPositions S (nilShape S A), positions, if_pos rfl] at hj
    exact (S.memZero _ hj).elim
  obtain ⟨g, hg⟩ := hArgs
  have h := S.nodeMem σ hg
  change S.mem _ (S.Fiber (signature S A) ((signature S A).result S.zero)) at h
  rw [nilResult] at h
  exact ⟨_, h⟩

theorem consAt (hn : S.mem n (natSet S)) (ha : S.mem a A)
    (tail : S.mem t (S.Fiber (signature S A) n)) :
    ∃ v, S.mem v (S.Fiber (signature S A) (succ S n)) := by
  let σ := signature S A
  let tag := S.pair n a
  have hArgs : ∃ g, S.Args σ tag g := by
    refine ⟨S.tabulate (fun _ : S.Member (σ.children tag) => t),
      consShape S hn ha, S.tabulateMem _ (fun j => ?_)⟩
    change S.mem t (S.Fiber (signature S A) ((signature S A).next (S.pair n a) j.val))
    rwa [evalLength S (consShape S hn ha), consLength S hn ha]
  obtain ⟨g, hg⟩ := hArgs
  have h := S.nodeMem σ hg
  change S.mem _ (S.Fiber (signature S A) ((signature S A).result (S.pair n a))) at h
  rw [consResult S hn ha] at h
  exact ⟨_, h⟩

-- The Nil shape cannot be selected at a successor index.
theorem nilExcludedAtSucc (A n : V) : (signature S A).result S.zero ≠ succ S n := by
  rw [nilResult]
  exact fun e => S.pairNeZero S.zero n e.symm

end CCGo.Source.InductiveDeclExamples.Vec
