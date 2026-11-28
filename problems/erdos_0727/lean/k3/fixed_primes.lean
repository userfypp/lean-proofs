module

public import problems.erdos_0727.lean.k3.family
public import problems.erdos_0727.lean.quadratic.fixed_primes

/-!
# Erdős #727, k = 3: fixed primes

For a fixed prime `p`, almost every `t` satisfies the condition at `p` for the family
`n = F t = 210t² + 391t + 179`.

* `card_valuation_large_le`: the `t` with `v_p((n+1)(n+2)(n+3)) > 6h` fall in at most six
  classes modulo `p^(h+1)`, one for each linear form.
* `fixed_prime_bad_density`: Lemma 1, from `fixed_prime_bad_density_quad` with
  `A = 210`, `B = 391`, `C = 179`.
-/

@[expose] public section

namespace Erdos727.K3

open Finset Filter

theorem card_valuation_large_le {p : ℕ} (hp : p.Prime) (h T : ℕ) :
    (((Icc T (2 * T)).filter fun t =>
      6 * h < ((F t + 1) * (F t + 2) * (F t + 3)).factorization p).card : ℝ)
      ≤ 6 * ((T + 1) / p ^ (h + 1) + 1) := by
  have hsub : (Icc T (2 * T)).filter
      (fun t => 6 * h < ((F t + 1) * (F t + 2) * (F t + 3)).factorization p)
      ⊆ ((((Icc T (2 * T)).filter fun t => p ^ (h + 1) ∣ 6 * t + 5) ∪
          ((Icc T (2 * T)).filter fun t => p ^ (h + 1) ∣ 35 * t + 36)) ∪
        (((Icc T (2 * T)).filter fun t => p ^ (h + 1) ∣ 1 * t + 1) ∪
          ((Icc T (2 * T)).filter fun t => p ^ (h + 1) ∣ 210 * t + 181))) ∪
        (((Icc T (2 * T)).filter fun t => p ^ (h + 1) ∣ 14 * t + 13) ∪
          ((Icc T (2 * T)).filter fun t => p ^ (h + 1) ∣ 15 * t + 14)) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_union] at ht ⊢
    obtain ⟨hI, hv⟩ := ht
    rw [family_succ, family_add_two, family_add_three,
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)] at hv
    simp only [Finsupp.add_apply] at hv
    by_contra hcon
    push Not at hcon
    have key : ∀ x : ℕ, x ≠ 0 → ¬ p ^ (h + 1) ∣ x → x.factorization p ≤ h := by
      intro x hx hd
      by_contra hlt
      exact hd ((hp.pow_dvd_iff_le_factorization hx).2 (by omega))
    have a1 := key (6 * t + 5) (by omega) (fun hd => (hcon.1.1.1 hI) hd)
    have a2 := key (35 * t + 36) (by omega) (fun hd => (hcon.1.1.2 hI) hd)
    have a3 := key (t + 1) (by omega) (fun hd => (hcon.1.2.1 hI) (by simpa using hd))
    have a4 := key (210 * t + 181) (by omega) (fun hd => (hcon.1.2.2 hI) hd)
    have a5 := key (14 * t + 13) (by omega) (fun hd => (hcon.2.1 hI) hd)
    have a6 := key (15 * t + 14) (by omega) (fun hd => (hcon.2.2 hI) hd)
    omega
  have hc := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _)
        (Finset.card_union_le _ _)))
      (Finset.card_union_le _ _)))
  have b1 := Erdos727.card_dvd_linear_le hp h T 6 5 (by
    intro h6 h5
    have := (Nat.le_of_dvd (by norm_num) h5); have := hp.two_le
    have h6' := (Nat.le_of_dvd (by norm_num) h6)
    interval_cases p <;> omega)
  have b2 := Erdos727.card_dvd_linear_le hp h T 35 36 (by
    intro h35 h36
    have := (Nat.le_of_dvd (by norm_num) h36); have := hp.two_le
    have h35' := (Nat.le_of_dvd (by norm_num) h35)
    interval_cases p <;> omega)
  have b3 := Erdos727.card_dvd_linear_le hp h T 1 1 (by
    intro h1 _; exact hp.one_lt.ne' (Nat.dvd_one.1 h1))
  have b4 := Erdos727.card_dvd_linear_le hp h T 210 181 (by
    intro h210 h181
    have := (Nat.le_of_dvd (by norm_num) h181); have := hp.two_le
    have h210' := (Nat.le_of_dvd (by norm_num) h210)
    interval_cases p <;> omega)
  have b5 := Erdos727.card_dvd_linear_le hp h T 14 13 (by
    intro h14 h13
    have := (Nat.le_of_dvd (by norm_num) h13); have := hp.two_le
    have h14' := (Nat.le_of_dvd (by norm_num) h14)
    interval_cases p <;> omega)
  have b6 := Erdos727.card_dvd_linear_le hp h T 15 14 (by
    intro h15 h14
    have := (Nat.le_of_dvd (by norm_num) h14); have := hp.two_le
    have h15' := (Nat.le_of_dvd (by norm_num) h15)
    interval_cases p <;> omega)
  have hT : (T : ℝ) / p ^ (h + 1) ≤ (T + 1) / p ^ (h + 1) := by
    gcongr; linarith
  have hcast : ((T / p ^ (h + 1) : ℕ) : ℝ) ≤ (T : ℝ) / p ^ (h + 1) := by
    exact_mod_cast Nat.cast_div_le
  have hc' : (_ : ℝ) ≤ _ := Nat.cast_le.2 hc
  push_cast at hc'
  have c1 : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 b1
  have c2 : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 b2
  have c3 : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 b3
  have c4 : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 b4
  have c5 : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 b5
  have c6 : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 b6
  push_cast at c1 c2 c3 c4 c5 c6
  linarith

theorem fixed_prime_bad_density {p : ℕ} (hp : p.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, (((Icc T (2 * T)).filter fun t =>
      ((2 * F t).choose (F t)).factorization p
        < 2 * ((F t + 1) * (F t + 2) * (F t + 3)).factorization p).card : ℝ) ≤ ε * T := by
  have := Erdos727.fixed_prime_bad_density_quad (A := 210) (B := 391) (C := 179) (by norm_num)
    (by norm_num) (by decide) (fun t => (F t + 1) * (F t + 2) * (F t + 3)) 6 hp
    (fun h T => by rw [Nat.cast_ofNat]; exact card_valuation_large_le hp h T) hε
  rw [F_eq_quad]
  exact this

end Erdos727.K3

end
