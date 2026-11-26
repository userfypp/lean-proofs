module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring

/-!
# Sumas con la notación `∑` de Mathlib

`Finset.sum_range_succ` separa el último término y `ring` hace el álgebra.
-/

@[expose] public section

namespace Demostraciones

open Finset

/-- Fórmula de Gauss con `∑`. -/
theorem gauss' (n : ℕ) : 2 * ∑ i ∈ range (n + 1), i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

/-- **Teorema de Nicómaco**: `1³ + 2³ + ⋯ + n³ = (1 + 2 + ⋯ + n)²`,
    escrito como `4 · ∑ i³ = (n(n+1))²`. -/
theorem nicomaco (n : ℕ) : 4 * ∑ i ∈ range (n + 1), i ^ 3 = (n * (n + 1)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

end Demostraciones

end
