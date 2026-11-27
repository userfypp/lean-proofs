module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Erdős #727, k = 2: statement

Are there infinitely many `n` with `((n+2)!)² ∣ (2n)!`?

`good_iff` reduces the condition to `((n+1)(n+2))² ∣ C(2n, n)` and `good_iff_factorization`
writes it prime by prime. By Kummer's theorem (`Nat.factorization_choose`),
`v_p(C(2n, n))` is the number of carries when adding `n + n` in base `p`.
-/

@[expose] public section

namespace Erdos727

open Nat Finset

/-- `n` satisfies the condition of the problem for `k = 2`. -/
def Good (n : ℕ) : Prop := ((n + 2)!) ^ 2 ∣ (2 * n)!

/-- The (open) statement of the problem for `k = 2`. -/
def Statement : Prop := {n : ℕ | Good n}.Infinite

/-- Reduction. `((n+2)!)² ∣ (2n)!` if and only if `((n+1)(n+2))² ∣ C(2n, n)`. -/
theorem good_iff (n : ℕ) : Good n ↔ ((n + 1) * (n + 2)) ^ 2 ∣ (2 * n).choose n := by
  have h1 : (2 * n)! = (2 * n).choose n * (n ! * n !) := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at this
    rw [← this, mul_assoc]
  have h2 : ((n + 2)!) ^ 2 = ((n + 1) * (n + 2)) ^ 2 * (n ! * n !) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    ring
  unfold Good
  rw [h1, h2]
  exact Nat.mul_dvd_mul_iff_right (by positivity)

/-- Exact criterion. `n` is good if and only if, for every prime `p`,
`2 · v_p((n+1)(n+2)) ≤ v_p(C(2n, n))` (and `v_p(C(2n, n))` is the number of carries
when adding `n + n` in base `p`, by Kummer's theorem: `Nat.factorization_choose`). -/
theorem good_iff_factorization (n : ℕ) : Good n ↔
    ∀ p, 2 * ((n + 1) * (n + 2)).factorization p ≤ ((2 * n).choose n).factorization p := by
  have hC : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hm : ((n + 1) * (n + 2)) ^ 2 ≠ 0 := by positivity
  rw [good_iff, ← Nat.factorization_le_iff_dvd hm hC, Finsupp.le_def, Nat.factorization_pow]
  simp [mul_comm]

/-! Concrete cases, checked by the kernel. -/

set_option maxRecDepth 20000 in
theorem good_208 : Good 208 := by unfold Good; decide

set_option maxRecDepth 20000 in
theorem good_458 : Good 458 := by unfold Good; decide

/-- `n = 1` is not good: `(3!)² = 36` does not divide `2! = 2`. -/
theorem not_good_1 : ¬ Good 1 := by unfold Good; decide

end Erdos727

end
