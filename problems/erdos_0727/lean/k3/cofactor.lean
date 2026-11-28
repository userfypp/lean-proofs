module

public import problems.erdos_0727.lean.k3.family
public import problems.erdos_0727.lean.family
public import Mathlib.Data.Nat.Totient
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum

/-!
# Erdős #727, k = 3: the cofactor argument

If a large prime `p` divides the form `L = a t + b = c p` with partner `L' = a' t + b'`
and `D = a b' − a' b`, then `a (n + j) = c p (a' c p + D)`. Writing `a' c² = a K + s`, the
second base-`p` digit of `n` is about `(s / a) · p`, so it carries unless `s / a` is small.
This depends only on `p mod a` (through `c ≡ b p⁻¹ mod a`), so only the bad residue classes
`badRes` can fail.

* `carry_two_of_cofactor`: the carry at position 2.
* `badRes`, `badForms`, `badShare`: the bad classes and their total share `5/6`.
* `sq_dvd_of_large`: if `p ≥ 2(211 + 41c)` and `p mod a` is not bad, then `p² ∣ C(2n, n)`.
-/

@[expose] public section

namespace Erdos727.K3

open Nat

/-- Carry at position 2 for the cofactor shape `a (n + j − K p²) = p (s p + D c)`. -/
theorem carry_two_of_cofactor {n p j a s : ℕ} {K D c : ℤ} (hp : p.Prime) (hj : 2 * j ≤ p)
    (hsa : s < a)
    (h : (a : ℤ) * ((n : ℤ) + j - K * (p : ℤ) ^ 2) = p * (s * p + D * c)) (hc : 0 < c)
    (hbig : 2 * ((a : ℤ) + |D| * c + 1) ≤ p) (hs : a < 2 * s ∨ (s = 0 ∧ D < 0)) :
    p ^ 2 ≤ 2 * (n % p ^ 2) := by
  have hpZ : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hjZ : 2 * (j : ℤ) ≤ p := by exact_mod_cast hj
  have haZ : (0 : ℤ) < a := by exact_mod_cast (by omega : 0 < a)
  have hsZ : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  have hsaZ : (s : ℤ) < a := by exact_mod_cast hsa
  have hjn : (0 : ℤ) ≤ j := Nat.cast_nonneg j
  obtain ⟨E, hE⟩ : ∃ E : ℤ, E = |D| := ⟨_, rfl⟩
  rw [← hE] at hbig
  have hE0 : 0 ≤ E := hE ▸ abs_nonneg D
  have hD1 : D ≤ E := hE ▸ le_abs_self D
  have hD2 : -E ≤ D := hE ▸ neg_abs_le D
  have hDc1 : D * c ≤ E * c := mul_le_mul_of_nonneg_right hD1 hc.le
  have hDc2 : -(E * c) ≤ D * c := by nlinarith
  have hEc : 0 ≤ E * c := mul_nonneg hE0 hc.le
  have hap : (a : ℤ) < p := by linarith
  have hcop : IsCoprime (a : ℤ) (p : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    refine Nat.Coprime.symm ((hp.coprime_iff_not_dvd).2 fun hd => ?_)
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hdvd : (a : ℤ) ∣ s * p + D * c := by
    have : (a : ℤ) ∣ p * (s * p + D * c) := Dvd.intro _ h
    exact hcop.dvd_of_dvd_mul_left this
  obtain ⟨μ, hμ⟩ := hdvd
  have hm : (n : ℤ) + j - K * (p : ℤ) ^ 2 = p * μ := by
    have : (a : ℤ) * ((n : ℤ) + j - K * (p : ℤ) ^ 2) = a * (p * μ) := by
      rw [h, hμ]; ring
    exact mul_left_cancel₀ haZ.ne' this
  have hn : (n : ℤ) = K * p ^ 2 + (μ * p - j) := by linarith
  clear h hm hcop
  rcases hs with hs | ⟨hs0, hD⟩
  · -- `a < 2 s`: `1 ≤ μ < p` and `2 μ ≥ p + 1`
    have hsZ2 : (a : ℤ) < 2 * s := by exact_mod_cast hs
    have hs1 : (1 : ℤ) ≤ s := by linarith
    have hsp : (p : ℤ) ≤ s * p := by nlinarith
    have hsp2 : (s : ℤ) * p ≤ (a - 1) * p := by nlinarith
    have hμ1 : 1 ≤ μ := by
      by_contra hneg
      have : μ ≤ 0 := by omega
      nlinarith [mul_nonneg haZ.le (neg_nonneg.2 this)]
    have hμ2 : μ < p := by
      by_contra hneg
      have : (p : ℤ) ≤ μ := not_lt.1 hneg
      nlinarith [mul_le_mul_of_nonneg_left this haZ.le]
    have hμ3 : (p : ℤ) + 1 ≤ 2 * μ := by
      by_contra hneg
      have : 2 * μ ≤ p := by omega
      nlinarith [mul_le_mul_of_nonneg_left this haZ.le]
    refine carry_two_of_decomp K (μ * p - j) hn ?_ ?_ ?_
    · nlinarith
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_right hμ3 (by linarith : (0 : ℤ) ≤ p)]
  · -- `s = 0`, `D < 0`: `μ ≤ −1`, use `K − 1`
    subst hs0
    have hμ' : D * c = a * μ := by simpa using hμ
    clear hμ
    have hD' : D ≤ -1 := by linarith
    have hDc : D * c < 0 := mul_neg_of_neg_of_pos hD hc
    have hμ1 : μ ≤ -1 := by
      by_contra hneg
      have : 0 ≤ μ := by omega
      nlinarith [mul_nonneg haZ.le this]
    have hμ3 : -(E * c) ≤ μ := by
      have ha1 : (0 : ℤ) ≤ a - 1 := by omega
      have h6 := mul_nonneg ha1 (by linarith : (0 : ℤ) ≤ -μ)
      have e : ((a : ℤ) - 1) * -μ = -(a * μ) + μ := by ring
      linarith
    have h4 : (p : ℤ) + 1 ≤ 2 * (p + μ) := by linarith
    have h5 : (p : ℤ) + μ ≤ p - 1 := by linarith
    have hp0 : (0 : ℤ) ≤ p := by linarith
    refine carry_two_of_decomp (K - 1) ((p + μ) * p - j) (by rw [hn]; ring) ?_ ?_ ?_
    · nlinarith [mul_le_mul_of_nonneg_right h4 hp0]
    · nlinarith [mul_le_mul_of_nonneg_right h5 hp0]
    · nlinarith [mul_le_mul_of_nonneg_right h4 hp0]

/-- The bad residue classes `p mod a` of the form `a t + b`. -/
def badRes : ℕ × ℕ → Finset ℕ
  | (35, 36) => {1, 6, 29, 34}
  | (210, 181) => {1, 23, 29, 37, 41, 47, 71, 103, 107, 139, 163, 169, 173, 181, 187, 209}
  | (14, 13) => {1, 13}
  | _ => ∅

/-- The forms with a nonempty set of bad classes. -/
def badForms : Finset (ℕ × ℕ) := {(35, 36), (210, 181), (14, 13)}

theorem badRes_coprime : ∀ ab ∈ forms, ∀ r ∈ badRes ab, r.Coprime ab.1 ∧ r < ab.1 := by
  decide

theorem badRes_eq_empty {ab : ℕ × ℕ} (h : ab ∈ forms) (h' : ab ∉ badForms) : badRes ab = ∅ := by
  revert ab; decide

theorem badShare :
    ∑ ab ∈ badForms, (((badRes ab).card : ℕ) : ℝ) / ((Nat.totient ab.1 : ℕ) : ℝ) = 5 / 6 := by
  have h35 : Nat.totient 35 = 24 := by decide +kernel
  have h210 : Nat.totient 210 = 48 := by decide +kernel
  have h14 : Nat.totient 14 = 6 := by decide +kernel
  have e : badForms = {(35, 36), (210, 181), (14, 13)} := rfl
  rw [e, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [h35, h210, h14]
  have c1 : (badRes (35, 36)).card = 4 := by decide
  have c2 : (badRes (210, 181)).card = 16 := by decide
  have c3 : (badRes (14, 13)).card = 2 := by decide
  rw [c1, c2, c3]
  norm_num

/-! Residue tables: for `r = p mod a` and `c ≡ b r⁻¹ (mod a)`, outside the bad classes
`a < 2 (a' c² mod a)`. -/

theorem table_6 : ∀ r c : Fin 6, (c.val * r.val) % 6 = 5 % 6 → r.val ∉ badRes (6, 5) →
    6 < 2 * (35 * c.val * c.val % 6) := by decide +kernel

theorem table_35 : ∀ r c : Fin 35, (c.val * r.val) % 35 = 36 % 35 → r.val ∉ badRes (35, 36) →
    35 < 2 * (6 * c.val * c.val % 35) := by decide +kernel

set_option maxRecDepth 100000 in
theorem table_210 : ∀ r c : Fin 210, (c.val * r.val) % 210 = 181 % 210 →
    r.val ∉ badRes (210, 181) → 210 < 2 * (1 * c.val * c.val % 210) := by decide +kernel

theorem table_14 : ∀ r c : Fin 14, (c.val * r.val) % 14 = 13 % 14 → r.val ∉ badRes (14, 13) →
    14 < 2 * (15 * c.val * c.val % 14) := by decide +kernel

theorem table_15 : ∀ r c : Fin 15, (c.val * r.val) % 15 = 14 % 15 → r.val ∉ badRes (15, 14) →
    15 < 2 * (14 * c.val * c.val % 15) := by decide +kernel

theorem mod_sq (a a' c : ℕ) : a' * c * c % a = a' * (c % a) * (c % a) % a :=
  (((Nat.mod_modEq c a).symm.mul_left a').mul (Nat.mod_modEq c a).symm)

/-- The general step: a form `L = a t + b = c p` with partner `L'`, `n + j = L L'`. -/
theorem sq_dvd_aux {t p c a b a' b' j Dn : ℕ} {D : ℤ} (hp : p.Prime) (hc : 0 < c) (ha : 0 < a)
    (hj0 : 0 < j) (hj : 2 * j ≤ p) (hL : a * t + b = c * p) (hD : (a : ℤ) * b' - a' * b = D)
    (hDn : |D| ≤ Dn) (hF : F t + j = (a * t + b) * (a' * t + b'))
    (hbig : 2 * (a + Dn * c + 1) ≤ p)
    (hs : a < 2 * (a' * c * c % a) ∨ (a' * c * c % a = 0 ∧ D < 0)) :
    p ^ 2 ∣ (2 * F t).choose (F t) := by
  have hdvd : p ∣ F t + j := by
    rw [hF, hL]; exact (dvd_mul_left p c).mul_right _
  have c1 := carry_one_of_dvd_add hj0 hj hdvd
  have hK : ((a' : ℤ) * c * c) = a * ((a' * c * c / a : ℕ) : ℤ) + ((a' * c * c % a : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod (a' * c * c) a).symm
  have hF' : (F t : ℤ) + j = (a * t + b) * (a' * t + b') := by exact_mod_cast hF
  have hL' : (a : ℤ) * t + b = c * p := by exact_mod_cast hL
  have hbigZ : 2 * ((a : ℤ) + |D| * c + 1) ≤ p := by
    have h1 : |D| * (c : ℤ) ≤ Dn * c :=
      mul_le_mul_of_nonneg_right hDn (Nat.cast_nonneg c)
    have h2 : (2 * (a + Dn * c + 1) : ℤ) ≤ p := by exact_mod_cast hbig
    linarith
  have c2 := carry_two_of_cofactor (n := F t) (j := j) (a := a) (s := a' * c * c % a)
    (K := ((a' * c * c / a : ℕ) : ℤ)) (D := D) (c := (c : ℤ)) hp hj (Nat.mod_lt _ ha)
    (by linear_combination (a : ℤ) * hF' + ((a' : ℤ) * ((a : ℤ) * t + b + c * p) +
      ((a : ℤ) * b' - a' * b)) * hL' + (p : ℤ) ^ 2 * hK + (c : ℤ) * p * hD)
    (by exact_mod_cast hc) hbigZ hs
  exact sq_dvd_of_carries hp c1 c2

/-- Large primes: if `a t + b = c p` with `p` large and `p mod a` not a bad class, then
`p² ∣ C(2n, n)` for `n = F t`. -/
theorem sq_dvd_of_large {t p c : ℕ} {ab : ℕ × ℕ} (hab : ab ∈ forms) (hp : p.Prime) (hc : 0 < c)
    (ht : ab.1 * t + ab.2 = c * p) (hbig : 2 * (210 + 41 * c + 1) ≤ p)
    (hr : p % ab.1 ∉ badRes ab) : p ^ 2 ∣ (2 * F t).choose (F t) := by
  obtain ⟨a, b⟩ := ab
  dsimp only at ht hr
  rw [mem_forms] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 : (c % 6 * (p % 6)) % 6 = 5 % 6 := by rw [← Nat.mul_mod, ← ht]; omega
    have key := table_6 ⟨p % 6, Nat.mod_lt _ (by norm_num)⟩ ⟨c % 6, Nat.mod_lt _ (by norm_num)⟩
      h1 hr
    exact sq_dvd_aux (a' := 35) (b' := 36) (j := 1) (Dn := 41) (D := 41) hp hc (by norm_num)
      (by norm_num) (by omega) ht (by norm_num) (by norm_num) (by rw [family_succ])
      (by omega) (Or.inl (by rw [mod_sq]; simpa using key))
  · have h1 : (c % 35 * (p % 35)) % 35 = 36 % 35 := by
      rw [← Nat.mul_mod, ← ht]; omega
    have key := table_35 ⟨p % 35, Nat.mod_lt _ (by norm_num)⟩ ⟨c % 35, Nat.mod_lt _ (by norm_num)⟩
      h1 hr
    exact sq_dvd_aux (a' := 6) (b' := 5) (j := 1) (Dn := 41) (D := -41) hp hc (by norm_num)
      (by norm_num) (by omega) ht (by norm_num) (by norm_num) (by rw [family_succ]; ring)
      (by omega) (Or.inl (by rw [mod_sq]; simpa using key))
  · exact sq_dvd_aux (a' := 210) (b' := 181) (j := 2) (Dn := 29) (D := -29) hp hc (by norm_num)
      (by norm_num) (by omega) ht (by norm_num) (by norm_num) (by rw [family_add_two]; ring)
      (by omega) (Or.inr ⟨Nat.mod_one _, by norm_num⟩)
  · have h1 : (c % 210 * (p % 210)) % 210 = 181 % 210 := by
      rw [← Nat.mul_mod, ← ht]; omega
    have key := table_210 ⟨p % 210, Nat.mod_lt _ (by norm_num)⟩
      ⟨c % 210, Nat.mod_lt _ (by norm_num)⟩ h1 hr
    exact sq_dvd_aux (a' := 1) (b' := 1) (j := 2) (Dn := 29) (D := 29) hp hc (by norm_num)
      (by norm_num) (by omega) ht (by norm_num) (by norm_num) (by rw [family_add_two]; ring)
      (by omega) (Or.inl (by rw [mod_sq]; simpa using key))
  · have h1 : (c % 14 * (p % 14)) % 14 = 13 % 14 := by
      rw [← Nat.mul_mod, ← ht]; omega
    have key := table_14 ⟨p % 14, Nat.mod_lt _ (by norm_num)⟩ ⟨c % 14, Nat.mod_lt _ (by norm_num)⟩
      h1 hr
    exact sq_dvd_aux (a' := 15) (b' := 14) (j := 3) (Dn := 1) (D := 1) hp hc (by norm_num)
      (by norm_num) (by omega) ht (by norm_num) (by norm_num) (by rw [family_add_three])
      (by omega) (Or.inl (by rw [mod_sq]; simpa using key))
  · have h1 : (c % 15 * (p % 15)) % 15 = 14 % 15 := by
      rw [← Nat.mul_mod, ← ht]; omega
    have key := table_15 ⟨p % 15, Nat.mod_lt _ (by norm_num)⟩ ⟨c % 15, Nat.mod_lt _ (by norm_num)⟩
      h1 hr
    exact sq_dvd_aux (a' := 14) (b' := 13) (j := 3) (Dn := 1) (D := -1) hp hc (by norm_num)
      (by norm_num) (by omega) ht (by norm_num) (by norm_num) (by rw [family_add_three]; ring)
      (by omega) (Or.inl (by rw [mod_sq]; simpa using key))

end Erdos727.K3

end
