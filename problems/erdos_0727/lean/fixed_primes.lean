module

public import problems.erdos_0727.lean.family
public import problems.erdos_0727.lean.quadratic.fixed_primes

/-!
# Lemma 1 of the note: fixed primes

For a fixed prime `p`, almost every `t` satisfies the condition at `p`:
`#{t ∈ [T, 2T] : v_p(C(2n, n)) < 2·v_p((n+1)(n+2))} = o(T)` with `n = F(t)`.

* `card_valuation_large_le`: the `t` with `v_p((n+1)(n+2)) > 4h` fall in at most four
  classes modulo `p^(h+1)`.
* `fixed_prime_bad_density`: Lemma 1, from `fixed_prime_bad_density_quad` with `A = 6`,
  `B = 11`, `C = 3`, `m = 4` and `Dv = (F + 1)(F + 2)`.
-/

@[expose] public section

namespace Erdos727

open Finset Filter

theorem card_valuation_large_le {p : ℕ} (hp : p.Prime) (h T : ℕ) :
    (((Icc T (2 * T)).filter fun t => 4 * h < ((F t + 1) * (F t + 2)).factorization p).card : ℝ)
      ≤ 4 * ((T + 1) / p ^ (h + 1) + 1) := by
  have hsub : (Icc T (2 * T)).filter (fun t => 4 * h < ((F t + 1) * (F t + 2)).factorization p)
      ⊆ (((Icc T (2 * T)).filter fun t => p ^ (h + 1) ∣ 2 * t + 1) ∪
          ((Icc T (2 * T)).filter fun t => p ^ (h + 1) ∣ 3 * t + 4)) ∪
        (((Icc T (2 * T)).filter fun t => p ^ (h + 1) ∣ 1 * t + 1) ∪
          ((Icc T (2 * T)).filter fun t => p ^ (h + 1) ∣ 6 * t + 5)) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_union] at ht ⊢
    obtain ⟨hI, hv⟩ := ht
    rw [family_succ, family_add_two,
      show (2 * t + 1) * (3 * t + 4) * ((t + 1) * (6 * t + 5))
        = ((2 * t + 1) * (3 * t + 4)) * ((t + 1) * (6 * t + 5)) from rfl,
      Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)] at hv
    simp only [Finsupp.add_apply] at hv
    by_contra hcon
    push Not at hcon
    have key : ∀ x : ℕ, x ≠ 0 → ¬ p ^ (h + 1) ∣ x → x.factorization p ≤ h := by
      intro x hx hd
      by_contra hlt
      exact hd ((hp.pow_dvd_iff_le_factorization hx).2 (by omega))
    have a1 := key (2 * t + 1) (by omega) (fun hd => (hcon.1.1 hI) hd)
    have a2 := key (3 * t + 4) (by omega) (fun hd => (hcon.1.2 hI) hd)
    have a3 := key (t + 1) (by omega) (fun hd => (hcon.2.1 hI) (by simpa using hd))
    have a4 := key (6 * t + 5) (by omega) (fun hd => (hcon.2.2 hI) hd)
    omega
  have hc := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _)
      (Finset.card_union_le _ _)))
  have b1 := card_dvd_linear_le hp h T 2 1 (by
    intro h2 _; have := (Nat.le_of_dvd (by norm_num) h2); have := hp.two_le
    have : p = 2 := by omega
    subst this; omega)
  have b2 := card_dvd_linear_le hp h T 3 4 (by
    intro h3 h4
    have := (Nat.le_of_dvd (by norm_num) h3); have := hp.two_le
    have : p = 2 ∨ p = 3 := by omega
    rcases this with rfl | rfl <;> omega)
  have b3 := card_dvd_linear_le hp h T 1 1 (by
    intro h1 _; exact hp.one_lt.ne' (Nat.dvd_one.1 h1))
  have b4 := card_dvd_linear_le hp h T 6 5 (by
    intro h6 h5
    have := (Nat.le_of_dvd (by norm_num) h5); have := hp.two_le
    have h6' := (Nat.le_of_dvd (by norm_num) h6)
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
  push_cast at c1 c2 c3 c4
  linarith

theorem fixed_prime_bad_density {p : ℕ} (hp : p.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, (((Icc T (2 * T)).filter fun t =>
      ((2 * F t).choose (F t)).factorization p < 2 * ((F t + 1) * (F t + 2)).factorization p).card
        : ℝ) ≤ ε * T := by
  have := fixed_prime_bad_density_quad (A := 6) (B := 11) (C := 3) (by norm_num) (by norm_num)
    (by decide) (fun t => (F t + 1) * (F t + 2)) 4 hp
    (fun h T => by rw [Nat.cast_ofNat]; exact card_valuation_large_le hp h T) hε
  rw [F_eq_quad]
  exact this

end Erdos727

end
