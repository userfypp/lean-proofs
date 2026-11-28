module

public import problems.erdos_0727.lean.kummer
public import problems.erdos_0727.lean.quadratic.basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Zify

/-!
# Erdős #727, k = 2: the family `n = 6t² + 11t + 3`

Algebraic part of the candidate argument (see `../README.md`).

* `family_succ`, `family_add_two`: `n + 1 = (2t+1)(3t+4)` and `n + 2 = (t+1)(6t+5)`.
* `F_eq_quad`: `F = quad 6 11 3`, so the lemmas of `quadratic/` apply to `F`.
* `sq_dvd_of_dvd_two_mul_add_one`, `sq_dvd_of_dvd_three_mul_add_four`,
  `sq_dvd_of_dvd_add_one`: if a prime `p ≥ 7` divides `2t+1`, `3t+4` or `t+1` with
  small cofactor `a` (`5a < p`, `10a < p`, `2a < p`), then `p² ∣ C(2n, n)`.
* `no_carry_two_of_dvd_six_mul_add_five`: if `6t + 5 = a·p` with `a < p`, there is never
  a carry at position 2. This is the only factor that can fail at large primes.
-/
@[expose] public section

namespace Erdos727

open Nat

/-- The family of the candidate argument. -/
def F (t : ℕ) : ℕ := 6 * t ^ 2 + 11 * t + 3

theorem F_eq_quad : F = quad 6 11 3 := by
  funext t; rfl

theorem family_succ (t : ℕ) : F t + 1 = (2 * t + 1) * (3 * t + 4) := by unfold F; ring

theorem family_add_two (t : ℕ) : F t + 2 = (t + 1) * (6 * t + 5) := by unfold F; ring

/-- If `n = K·p² + R` (in `ℤ`) with `0 ≤ R < p²` and `p² ≤ 2R`, there is a carry at position 2. -/
theorem carry_two_of_decomp {n p : ℕ} (K R : ℤ) (h : (n : ℤ) = K * p ^ 2 + R) (h0 : 0 ≤ R)
    (h1 : R < p ^ 2) (h2 : (p : ℤ) ^ 2 ≤ 2 * R) : p ^ 2 ≤ 2 * (n % p ^ 2) := by
  have hmod : (n : ℤ) % (p : ℤ) ^ 2 = R := by
    rw [h, add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]
  zify
  rw [hmod]
  exact h2

/-- With the first carry (position 1) and the second (position 2), `p² ∣ C(2n, n)`. -/
theorem sq_dvd_of_carries {n p : ℕ} (hp : p.Prime) (c1 : p ≤ 2 * (n % p))
    (c2 : p ^ 2 ≤ 2 * (n % p ^ 2)) : p ^ 2 ∣ (2 * n).choose n := by
  have : n % p ^ 2 ≤ n := Nat.mod_le _ _
  exact two_le_factorization_choose hp le_rfl one_lt_two (by omega) (by simpa using c1) c2

/-- Factor `2t + 1 = a·p` (divides `n + 1`): if `p ≥ 7` is prime and `5a < p`,
then `p² ∣ C(2n, n)` for `n = F t`. -/
theorem sq_dvd_of_dvd_two_mul_add_one {t a p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (ht : 2 * t + 1 = a * p) (ha : 5 * a < p) : p ^ 2 ∣ (2 * F t).choose (F t) := by
  -- `a` is odd because `2t + 1` is
  have hodd : a % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one a with h | h
    · have : (a * p) % 2 = 0 := by rw [Nat.mul_mod, h]; simp
      omega
    · exact h
  obtain ⟨b, rfl⟩ : ∃ b, a = 2 * b + 1 := ⟨a / 2, by omega⟩
  have c1 : p ≤ 2 * (F t % p) :=
    carry_one_of_dvd_succ (by omega) ⟨(2 * b + 1) * (3 * t + 4), by rw [family_succ, ht]; ring⟩
  -- `n = K·p² + R` with `K = 6b² + 6b + 1` and `2R = p² + 5ap − 2`
  refine sq_dvd_of_carries hp c1 (carry_two_of_decomp (6 * b ^ 2 + 6 * b + 1)
    ((F t : ℤ) - (6 * b ^ 2 + 6 * b + 1) * p ^ 2) (by ring) ?_ ?_ ?_)
  all_goals
    have hz : (2 * t + 1 : ℤ) = (2 * b + 1) * p := by exact_mod_cast ht
    have hF : (2 : ℤ) * F t = 3 * ((2 * b + 1) * p) ^ 2 + 5 * ((2 * b + 1) * p) - 2 := by
      unfold F; push_cast; linear_combination (3 * (2 * t + 1 + (2 * b + 1) * p) + 5) * hz
    have hp' : (7 : ℤ) ≤ p := by exact_mod_cast hp7
    have ha' : (5 : ℤ) * (2 * b + 1) < p := by exact_mod_cast ha
    nlinarith

/-- Factor `t + 1 = a·p` (divides `n + 2`): if `p ≥ 7` is prime and `2a < p`,
then `p² ∣ C(2n, n)` for `n = F t`. -/
theorem sq_dvd_of_dvd_add_one {t a p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (ht : t + 1 = a * p) (ha : 2 * a < p) : p ^ 2 ∣ (2 * F t).choose (F t) := by
  have c1 : p ≤ 2 * (F t % p) :=
    carry_one_of_dvd_add_two (by omega) ⟨a * (6 * t + 5), by rw [family_add_two, ht]; ring⟩
  -- `n = (6a² − 1)·p² + (p² − ap − 2)`
  refine sq_dvd_of_carries hp c1 (carry_two_of_decomp (6 * a ^ 2 - 1)
    ((F t : ℤ) - (6 * a ^ 2 - 1) * p ^ 2) (by ring) ?_ ?_ ?_)
  all_goals
    have hz : (t + 1 : ℤ) = a * p := by exact_mod_cast ht
    have hF : (F t : ℤ) = 6 * (a * p) ^ 2 - a * p - 2 := by
      unfold F; push_cast; linear_combination (6 * (t + 1 + a * p) - 1) * hz
    have hp' : (7 : ℤ) ≤ p := by exact_mod_cast hp7
    have ha' : (2 : ℤ) * a < p := by exact_mod_cast ha
    have ha0 : (0 : ℤ) < a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; omega
      · exact_mod_cast h
    nlinarith

/-- Factor `3t + 4 = a·p` (divides `n + 1`): if `p ≥ 7` is prime and `10a < p`,
then `p² ∣ C(2n, n)` for `n = F t`. -/
theorem sq_dvd_of_dvd_three_mul_add_four {t a p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (ht : 3 * t + 4 = a * p) (ha : 10 * a < p) : p ^ 2 ∣ (2 * F t).choose (F t) := by
  have c1 : p ≤ 2 * (F t % p) :=
    carry_one_of_dvd_succ (by omega) ⟨a * (2 * t + 1), by rw [family_succ, ht]; ring⟩
  -- `a` is not a multiple of 3 because `3t + 4` is not
  have h3 : a % 3 ≠ 0 := by
    intro h
    have : (a * p) % 3 = 0 := by rw [Nat.mul_mod, h]; simp
    omega
  have hz : (3 * t + 4 : ℤ) = a * p := by exact_mod_cast ht
  have h3F : (3 : ℤ) * F t = 2 * (a * p) ^ 2 - 5 * (a * p) - 3 := by
    unfold F; push_cast; linear_combination (2 * (3 * t + 4 + a * p) - 5) * hz
  have hp' : (7 : ℤ) ≤ p := by exact_mod_cast hp7
  have ha' : (10 : ℤ) * a < p := by exact_mod_cast ha
  -- `2a² = 3K + 2` according to `a ≡ 1` or `a ≡ 2 (mod 3)`
  obtain ⟨K, hK⟩ : ∃ K : ℤ, 2 * (a : ℤ) ^ 2 = 3 * K + 2 := by
    obtain ⟨e, he | he⟩ : ∃ e, a = 3 * e + 1 ∨ a = 3 * e + 2 := ⟨a / 3, by omega⟩
    · exact ⟨6 * e ^ 2 + 4 * e, by subst he; push_cast; ring⟩
    · exact ⟨6 * e ^ 2 + 8 * e + 2, by subst he; push_cast; ring⟩
  refine sq_dvd_of_carries hp c1 (carry_two_of_decomp K ((F t : ℤ) - K * p ^ 2)
    (by ring) ?_ ?_ ?_)
  all_goals
    have h3R : 3 * ((F t : ℤ) - K * p ^ 2) = 2 * (p : ℤ) ^ 2 - 5 * (a * p) - 3 := by
      linear_combination h3F + (p : ℤ) ^ 2 * hK
    nlinarith

/-- Factor `6t + 5 = a·p` (divides `n + 2`): if `p ≥ 7` is prime and `a < p`, there is no
carry at position 2 (`{n/p²} ≈ 1/6`). This is the only factor whose large primes
can fail; the analytic argument bounds how often that happens. -/
theorem no_carry_two_of_dvd_six_mul_add_five {t a p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (ht : 6 * t + 5 = a * p) (ha : a < p) : 2 * (F t % p ^ 2) < p ^ 2 := by
  -- `p ≡ ±1` and hence `a ≡ ±1 (mod 6)`
  have hp6 : p % 6 = 1 ∨ p % 6 = 5 := by
    have h2 : ¬ 2 ∣ p := fun h => by
      rcases hp.eq_one_or_self_of_dvd 2 h with h | h <;> omega
    have h3 : ¬ 3 ∣ p := fun h => by
      rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
    omega
  have ha6 : a % 6 = 1 ∨ a % 6 = 5 := by
    have hm : (a % 6 * (p % 6)) % 6 = 5 := by rw [← Nat.mul_mod, ← ht]; omega
    have : a % 6 < 6 := Nat.mod_lt _ (by norm_num)
    rcases hp6 with h | h <;> rw [h] at hm <;> omega
  have hz : (6 * t + 5 : ℤ) = a * p := by exact_mod_cast ht
  have h6F : (6 : ℤ) * F t = (a * p) ^ 2 + a * p - 12 := by
    unfold F; push_cast; linear_combination (6 * t + 5 + a * p + 1) * hz
  have hp' : (7 : ℤ) ≤ p := by exact_mod_cast hp7
  have ha' : (a : ℤ) < p := by exact_mod_cast ha
  obtain ⟨K, hK⟩ : ∃ K : ℤ, (a : ℤ) ^ 2 = 6 * K + 1 := by
    obtain ⟨e, he | he⟩ : ∃ e, a = 6 * e + 1 ∨ a = 6 * e + 5 := ⟨a / 6, by omega⟩
    · exact ⟨6 * e ^ 2 + 2 * e, by subst he; push_cast; ring⟩
    · exact ⟨6 * e ^ 2 + 10 * e + 4, by subst he; push_cast; ring⟩
  set R : ℤ := (F t : ℤ) - K * p ^ 2 with hR
  have h6R : 6 * R = (p : ℤ) ^ 2 + a * p - 12 := by
    rw [hR]; linear_combination h6F + (p : ℤ) ^ 2 * hK
  have h0 : 0 ≤ R := by nlinarith
  have h1 : R < (p : ℤ) ^ 2 := by nlinarith
  have hmod : (F t : ℤ) % (p : ℤ) ^ 2 = R := by
    rw [show (F t : ℤ) = K * p ^ 2 + R by rw [hR]; ring, add_comm,
      Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]
  zify
  rw [hmod]
  nlinarith

/-- Example: `t = 5` gives `n = 208`, and `11 ∣ 2t + 1` supplies its two carries. -/
example : 11 ^ 2 ∣ (2 * F 5).choose (F 5) :=
  sq_dvd_of_dvd_two_mul_add_one (by decide) (by norm_num) (show 2 * 5 + 1 = 1 * 11 by rfl)
    (by norm_num)

end Erdos727

end
