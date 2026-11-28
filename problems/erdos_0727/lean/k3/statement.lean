module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Erdős #727, k = 3: statement

Are there infinitely many `n` with `((n+3)!)² ∣ (2n)!`?

`good_iff` reduces the condition to `((n+1)(n+2)(n+3))² ∣ C(2n, n)` and
`good_iff_factorization` writes it prime by prime. The `carry_one_of_dvd_*` lemmas give the
first carry (position 1 of Kummer's theorem) for a prime dividing `n + j` with `2j ≤ p`.
-/

@[expose] public section

namespace Erdos727.K3

open Nat Finset

/-- `n` satisfies the condition of the problem for `k = 3`. -/
def Good (n : ℕ) : Prop := ((n + 3)!) ^ 2 ∣ (2 * n)!

/-- The (open) statement of the problem for `k = 3`. -/
def Statement : Prop := {n : ℕ | Good n}.Infinite

/-- Reduction. `((n+3)!)² ∣ (2n)!` if and only if `((n+1)(n+2)(n+3))² ∣ C(2n, n)`. -/
theorem good_iff (n : ℕ) : Good n ↔ ((n + 1) * (n + 2) * (n + 3)) ^ 2 ∣ (2 * n).choose n := by
  have h1 : (2 * n)! = (2 * n).choose n * (n ! * n !) := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at this
    rw [← this, mul_assoc]
  have h2 : ((n + 3)!) ^ 2 = ((n + 1) * (n + 2) * (n + 3)) ^ 2 * (n ! * n !) := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    ring
  unfold Good
  rw [h1, h2]
  exact Nat.mul_dvd_mul_iff_right (by positivity)

/-- Exact criterion. `n` is good if and only if, for every prime `p`,
`2 · v_p((n+1)(n+2)(n+3)) ≤ v_p(C(2n, n))`. -/
theorem good_iff_factorization (n : ℕ) : Good n ↔
    ∀ p, 2 * ((n + 1) * (n + 2) * (n + 3)).factorization p ≤
      ((2 * n).choose n).factorization p := by
  have hC : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hm : ((n + 1) * (n + 2) * (n + 3)) ^ 2 ≠ 0 := by positivity
  rw [good_iff, ← Nat.factorization_le_iff_dvd hm hC, Finsupp.le_def, Nat.factorization_pow]
  simp [mul_comm]

/-- If `p ∣ n + j` with `0 < j` and `2j ≤ p`, the last base-`p` digit of `n` is `p - j`,
so the first carry is automatic. -/
theorem carry_one_of_dvd_add {n p j : ℕ} (hj : 0 < j) (hp : 2 * j ≤ p) (h : p ∣ n + j) :
    p ≤ 2 * (n % p) := by
  have : n % p = p - j := by
    obtain ⟨c, hc⟩ := h
    have : n % p < p := Nat.mod_lt _ (by omega)
    have h3 : (n % p + j) % p = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hc, Nat.mul_mod_right]
    rcases Nat.lt_or_ge (n % p + j) p with h4 | h4
    · rw [Nat.mod_eq_of_lt h4] at h3; omega
    · rw [Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)] at h3; omega
  omega

theorem carry_one_of_dvd_succ {n p : ℕ} (hp : 2 ≤ p) (h : p ∣ n + 1) : p ≤ 2 * (n % p) :=
  carry_one_of_dvd_add (by omega) (by omega) h

theorem carry_one_of_dvd_add_two {n p : ℕ} (hp : 4 ≤ p) (h : p ∣ n + 2) : p ≤ 2 * (n % p) :=
  carry_one_of_dvd_add (by omega) (by omega) h

theorem carry_one_of_dvd_add_three {n p : ℕ} (hp : 6 ≤ p) (h : p ∣ n + 3) :
    p ≤ 2 * (n % p) :=
  carry_one_of_dvd_add (by omega) (by omega) h

end Erdos727.K3

end
