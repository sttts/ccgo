-- Mathlib runs locally in Lean's browser kernel, just like lean4.lean.
-- Imports download their dependencies once; later checks reuse the cache.
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Ring

-- Mathlib supplies mathematical definitions, notation and proof tactics.
#check Nat.Prime

theorem expandSquare (x y : Int) : (x + y)^2 = x^2 + 2*x*y + y^2 := by
  ring

-- Exercise: put the cursor on sorry, then replace it with `ring`.
example (x : Int) : (x + 1)^2 = x^2 + 2*x + 1 := by
  sorry

#eval (7 : Nat)^2

-- Prefer specific imports: importing all of Mathlib can exceed browser memory.
