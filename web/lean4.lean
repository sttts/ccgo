-- Real Lean 4, checked locally in your browser by Lean's elaborator and kernel.
-- This file uses Lean syntax. lean-tutorial.ccgo teaches ccgo's Lean Go tactics.
-- Opening a .lean file downloads Lean once; later visits reuse the browser cache.

-- A term is a proof of the proposition that is its type.
theorem identity (P : Prop) (h : P) : P := h

-- The same proof, written interactively. Move the cursor before and after `exact`.
theorem identityBy (P : Prop) (h : P) : P := by
  exact h

-- Exercise: put the cursor on `sorry`. Local shows P, Q, h and f.
-- Replace `sorry` with `exact f h` to close the goal Q.
example (P Q : Prop) (h : P) (f : P → Q) : Q := by
  sorry

-- Lean's commands produce output below their source lines.
#check identity
#eval (fun x : Nat => x + 1) 41

-- Unicode input: type \forall or \exists and accept its completion with Tab.
theorem quantified : ∀ P : Prop, P → P := by
  intro P h
  exact h

-- Save your own Lean files with the .lean extension, in the same file tree.
