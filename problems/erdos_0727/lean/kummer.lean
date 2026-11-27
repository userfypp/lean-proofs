module

public import problems.erdos_0727.lean.statement
public import Mathlib.Data.Nat.Squarefree

/-!
# Erdős #727, k = 2: carries

Consequences of Kummer's theorem used by the argument:

* `prime_sq_le`: if `n` is good, every prime of `(n+1)(n+2)` satisfies `p² ≤ 2n`.
* `two_le_factorization_choose`: two carries give `p² ∣ C(2n, n)`.
* `carry_one_of_dvd_succ`, `carry_one_of_dvd_add_two`: if `p` divides `n+1` or `n+2`,
  the first carry is automatic.
* `good_of_squarefree`: sufficient criterion when `(n+1)(n+2)` is squarefree.
-/

@[expose] public section

namespace Erdos727

open Nat Finset

/-- Necessary condition: if `n` is good, every prime dividing `(n+1)(n+2)`
satisfies `p² ≤ 2n`. Reason: primes `p > √(2n)` divide `C(2n, n)` at most once. -/
theorem prime_sq_le {n p : ℕ} (hn : Good n) (hp : p.Prime) (hd : p ∣ (n + 1) * (n + 2)) :
    p ^ 2 ≤ 2 * n := by
  rw [good_iff] at hn
  have hC : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h2 : p ^ 2 ∣ (2 * n).choose n := (pow_dvd_pow_of_dvd hd 2).trans hn
  rw [hp.pow_dvd_iff_le_factorization hC] at h2
  by_contra hlt
  have := Nat.factorization_choose_le_one (k := n) (show 2 * n < p ^ 2 by omega)
  omega

/-- Consequence: if `n ≥ 1` is good, `n + 1` is not prime. -/
theorem not_prime_succ {n : ℕ} (hn : Good n) : ¬ (n + 1).Prime := fun hp => by
  have := prime_sq_le hn hp (dvd_mul_right _ _)
  nlinarith

/-- Consequence: if `n` is good, `n + 2` is not prime. -/
theorem not_prime_add_two {n : ℕ} (hn : Good n) : ¬ (n + 2).Prime := fun hp => by
  have := prime_sq_le hn hp (dvd_mul_left _ _)
  nlinarith

/-- Kummer with two carries: if adding `n + n` in base `p` has carries at positions
`i < j` (with `p^j ≤ 2n`), then `p² ∣ C(2n, n)`. -/
theorem two_le_factorization_choose {n p i j : ℕ} (hp : p.Prime) (hi : 1 ≤ i) (hij : i < j)
    (hj : p ^ j ≤ 2 * n) (ci : p ^ i ≤ 2 * (n % p ^ i)) (cj : p ^ j ≤ 2 * (n % p ^ j)) :
    p ^ 2 ∣ (2 * n).choose n := by
  have hC : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [hp.pow_dvd_iff_le_factorization hC,
    Nat.factorization_choose hp (show n ≤ 2 * n by omega) (Nat.lt_succ_self _)]
  have hjlog : j ≤ Nat.log p (2 * n) :=
    Nat.le_log_of_pow_le hp.one_lt hj
  have hsub : ({i, j} : Finset ℕ) ⊆
      {x ∈ Ico 1 (Nat.log p (2 * n)).succ | p ^ x ≤ n % p ^ x + (2 * n - n) % p ^ x} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_Ico, show 2 * n - n = n by omega]
    rcases hx with rfl | rfl <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hij.ne] at this
  exact this

/-- First carry if `p ∣ n + 1`: the last digit of `n` in base `p` is `p − 1`. -/
theorem carry_one_of_dvd_succ {n p : ℕ} (hp : 2 ≤ p) (h : p ∣ n + 1) : p ≤ 2 * (n % p) := by
  have : n % p = p - 1 := by
    have h1 := Nat.mod_add_div n p
    obtain ⟨c, hc⟩ := h
    have : n % p < p := Nat.mod_lt _ (by omega)
    have h3 : (n % p + 1) % p = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hc, Nat.mul_mod_right]
    rcases Nat.lt_or_ge (n % p + 1) p with h4 | h4
    · rw [Nat.mod_eq_of_lt h4] at h3; omega
    · omega
  omega

/-- First carry if `p ∣ n + 2` and `p ≥ 4`: the last digit is `p − 2`. -/
theorem carry_one_of_dvd_add_two {n p : ℕ} (hp : 4 ≤ p) (h : p ∣ n + 2) :
    p ≤ 2 * (n % p) := by
  have : n % p = p - 2 := by
    obtain ⟨c, hc⟩ := h
    have : n % p < p := Nat.mod_lt _ (by omega)
    have h3 : (n % p + 2) % p = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hc, Nat.mul_mod_right]
    rcases Nat.lt_or_ge (n % p + 2) p with h4 | h4
    · rw [Nat.mod_eq_of_lt h4] at h3; omega
    · rw [Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)] at h3; omega
  omega

/-- Sufficient criterion: if `(n+1)(n+2)` is squarefree and every prime `p` dividing it
satisfies `p² ∣ C(2n, n)` (e.g. via two carries, `two_le_factorization_choose`),
then `n` is good. -/
theorem good_of_squarefree {n : ℕ} (hsq : Squarefree ((n + 1) * (n + 2)))
    (h : ∀ p, p.Prime → p ∣ (n + 1) * (n + 2) → p ^ 2 ∣ (2 * n).choose n) : Good n := by
  have hC : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [good_iff_factorization]
  intro p
  have hle := hsq.natFactorization_le_one p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ (n + 1) * (n + 2)
    · have := (hp.pow_dvd_iff_le_factorization hC).1 (h p hp hd)
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]; omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; omega

end Erdos727

end
