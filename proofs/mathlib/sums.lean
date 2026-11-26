module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Ring

/-!
# Teorema de Nicómaco

`1³ + 2³ + ⋯ + n³ = (1 + 2 + ⋯ + n)²`, escrito como `4 · ∑ i³ = (n(n+1))²`.
`Finset.sum_range_succ` separa el último término y `ring` hace el álgebra.
-/

@[expose] public section

namespace Proofs

open Finset

theorem nicomaco (n : ℕ) : 4 * ∑ i ∈ range (n + 1), i ^ 3 = (n * (n + 1)) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    ring

end Proofs

end
