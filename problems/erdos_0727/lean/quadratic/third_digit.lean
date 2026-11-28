module

public import problems.erdos_0727.lean.large_primes
public import problems.erdos_0727.lean.quadratic.digits

/-!
# The third digit for any quadratic family

Generalizes `card_no_carry_three_le` of `large_primes.lean` from `F` to `quad A B C`. For
`t = t₀ + p·s` the fraction `h·quad A B C t / p³` has phase
`(A h / p) s² + h (2 A t₀ + B) / p² · s` plus a constant, with `λ = 2 A |h| / p`.
-/

@[expose] public section

namespace Erdos727

open Finset Real

theorem phaseThreeEqQ (A B C : ℕ) (h : ℤ) (p t₀ s : ℕ) (hp : (p : ℝ) ≠ 0) :
    (h : ℝ) * ((quad A B C (t₀ + p * s) : ℝ) / (p : ℝ) ^ 3) =
      ((A * h / p) * (s : ℝ) ^ 2 + (h * (2 * A * t₀ + B) / (p : ℝ) ^ 2) * s) +
        h * (quad A B C t₀ : ℝ) / (p : ℝ) ^ 3 := by
  unfold quad
  push_cast
  field_simp
  ring

theorem normSumPhaseThreeQ (A B C : ℕ) (h : ℤ) (p t₀ S L : ℕ) (hp : (p : ℝ) ≠ 0) :
    ‖∑ s ∈ Ico S (S + L), e ((h : ℝ) * ((quad A B C (t₀ + p * s) : ℝ) / (p : ℝ) ^ 3))‖ =
      ‖∑ s ∈ Ico S (S + L),
        e ((A * h / p) * (s : ℝ) ^ 2 + (h * (2 * A * t₀ + B) / (p : ℝ) ^ 2) * s)‖ := by
  have key : ∀ s : ℕ, e ((h : ℝ) * ((quad A B C (t₀ + p * s) : ℝ) / (p : ℝ) ^ 3)) =
      e ((h : ℝ) * (quad A B C t₀ : ℝ) / (p : ℝ) ^ 3) *
        e ((A * h / p) * (s : ℝ) ^ 2 + (h * (2 * A * t₀ + B) / (p : ℝ) ^ 2) * s) := by
    intro s
    rw [phaseThreeEqQ A B C h p t₀ s hp, add_comm, e_add]
  rw [Finset.sum_congr rfl (fun s _ => key s), ← Finset.mul_sum, norm_mul, norm_e, one_mul]

theorem normSumThreeLeQ (A B C : ℕ) (hA : 0 < A) (h : ℤ) (hh : h ≠ 0) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ T₀ : ℝ, ∀ T : ℕ, T₀ ≤ T → ∀ p : ℕ, p.Prime → (T : ℝ) ^ (1 / 2 : ℝ) ≤ p →
      (p : ℝ) ≤ (T : ℝ) ^ (2 / 3 - η) → ∀ t₀ S L : ℕ, (T : ℝ) / (2 * p) ≤ L →
        ‖∑ s ∈ Ico S (S + L), e ((h : ℝ) * ((quad A B C (t₀ + p * s) : ℝ) / (p : ℝ) ^ 3))‖ ≤ δ * L := by
  set H : ℝ := |(h : ℝ)| with hH
  have hH1 : 1 ≤ H := by
    have := Int.one_le_abs hh
    rw [hH, ← Int.cast_abs]
    exact_mod_cast this
  have h3η : 0 < 3 * η := by linarith
  have hev : ∀ᶠ X : ℝ in Filter.atTop, 1 ≤ X ∧ 8 * A * H ≤ X ^ (1 / 2 : ℝ) ∧
      288 * A * H * (1 + (2 : ℕ) * Real.log X) ≤ δ ^ 2 * X ^ (1 / 2 : ℝ) ∧
      7056 * (1 + (2 : ℕ) * Real.log X) ≤ δ ^ 2 * X ^ (3 * η) := by
    have e2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (8 * A * H)
    have e3 := eventuallyOneAddLogLe 2 (c₁ := 288 * A * H) (c₂ := δ ^ 2) (a := 1 / 2)
      (by positivity) (by positivity) (by norm_num)
    have e4 := eventuallyOneAddLogLe 2 (c₁ := 7056) (c₂ := δ ^ 2) (a := 3 * η)
      (by norm_num) (by positivity) h3η
    filter_upwards [Filter.eventually_ge_atTop 1, e2, e3, e4] with X h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨T₀, fun T hT p hp hp1 hp2 t₀ S L hL => ?_⟩
  obtain ⟨hX1, hE2, hE3, hE4⟩ := hT₀ (T : ℝ) hT
  have hXpos : (0 : ℝ) < T := by linarith
  have hP2 : 2 ≤ p := hp.two_le
  have hP : (2 : ℝ) ≤ p := by exact_mod_cast hP2
  have hPpos : (0 : ℝ) < p := by linarith
  rw [normSumPhaseThreeQ A B C h p t₀ S L hPpos.ne']
  have hpX : (p : ℝ) ≤ T := by
    refine hp2.trans ?_
    have := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 2 / 3 - η ≤ 1)
    simpa using this
  have hApos : (A * (h : ℝ) / p) ≠ 0 := by
    have : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    positivity
  have hAabs : 2 * |A * (h : ℝ) / p| = 2 * A * H / p := by
    rw [abs_div, abs_mul, abs_of_pos hPpos, Nat.abs_cast]
    field_simp
    ring
  have hpH : 8 * A * H ≤ p := hE2.trans hp1
  have hpow : (p : ℝ) ^ (2 + 1) ≤ (T : ℝ) ^ (2 - 3 * η) := by
    calc (p : ℝ) ^ (2 + 1) ≤ ((T : ℝ) ^ (2 / 3 - η)) ^ (2 + 1) :=
          pow_le_pow_left₀ hPpos.le hp2 _
      _ = (T : ℝ) ^ (2 - 3 * η) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
          congr 1
          push_cast
          ring
  have hE4' : 7056 * (1 + (2 : ℕ) * Real.log T) * (T : ℝ) ^ (2 - 3 * η) ≤ δ ^ 2 * (T : ℝ) ^ 2 := by
    have hn : 0 ≤ (T : ℝ) ^ (2 - 3 * η) := Real.rpow_nonneg hXpos.le _
    have hXe : (T : ℝ) ^ (3 * η) * (T : ℝ) ^ (2 - 3 * η) = (T : ℝ) ^ 2 := by
      rw [← Real.rpow_add hXpos]; norm_num [Real.rpow_two]
    calc 7056 * (1 + (2 : ℕ) * Real.log T) * (T : ℝ) ^ (2 - 3 * η)
        ≤ δ ^ 2 * (T : ℝ) ^ (3 * η) * (T : ℝ) ^ (2 - 3 * η) :=
          mul_le_mul_of_nonneg_right hE4 hn
      _ = δ ^ 2 * (T : ℝ) ^ 2 := by rw [mul_assoc, hXe]
  have hA3 : 2 * |A * (h : ℝ) / p| ≤ 1 / 4 := by
    rw [hAabs, div_le_iff₀ hPpos]
    linarith
  have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA
  refine quadBoundQ (A := A) hAR (j₁ := 1) (H := H) hδ hP2 (by norm_num) hX1 hpX ?_ hAabs.le hA3 hpow ?_
    (hE3.trans (mul_le_mul_of_nonneg_left hp1 (by positivity))) hE4'
  · rw [hAabs, pow_one]
    exact div_le_div_of_nonneg_right (by nlinarith) hPpos.le
  · refine le_trans ?_ hL
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

theorem card_no_carry_three_le_quad (A B C : ℕ) (hA : 0 < A) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ T₀ : ℝ, ∀ T : ℕ, T₀ ≤ T → ∀ p : ℕ, p.Prime → (T : ℝ) ^ (1 / 2 : ℝ) ≤ p →
      (p : ℝ) ≤ (T : ℝ) ^ (2 / 3 - η) → ∀ t₀ S L : ℕ, (T : ℝ) / (2 * p) ≤ L →
        (((Ico S (S + L)).filter fun s => 2 * (quad A B C (t₀ + p * s) % p ^ 3) < p ^ 3).card : ℝ)
          ≤ (1 / 2 + ε) * L := by
  obtain ⟨K, δ, hδ, hK, hbox⟩ := card_box_le 1 hε
  have key : ∀ᶠ T : ℝ in Filter.atTop, ∀ k ∈ K, ∀ T' : ℕ, T = T' → ∀ p : ℕ, p.Prime →
      (T' : ℝ) ^ (1 / 2 : ℝ) ≤ p → (p : ℝ) ≤ (T' : ℝ) ^ (2 / 3 - η) →
      ∀ t₀ S L : ℕ, (T' : ℝ) / (2 * p) ≤ L →
        ‖∑ s ∈ Ico S (S + L), e ((k 0 : ℝ) * ((quad A B C (t₀ + p * s) : ℝ) / (p : ℝ) ^ 3))‖ ≤ δ * L := by
    refine (Filter.eventually_all_finset K).2 fun k hk => ?_
    obtain ⟨T₀, hT₀⟩ := normSumThreeLeQ A B C hA (k 0) (fun h0 => hK k hk (funext fun i => by
      rw [Subsingleton.elim i 0]; exact h0)) hδ hη
    refine Filter.eventually_atTop.2 ⟨T₀, fun T hT T' hTT' => ?_⟩
    subst hTT'
    exact hT₀ T' hT
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 key
  refine ⟨T₀, fun T hT p hp h1 h2 t₀ S L h3 => ?_⟩
  have hb := hbox (Ico S (S + L)) (fun s _ => (quad A B C (t₀ + p * s) : ℝ) / (p : ℝ) ^ 3)
    (fun k hk => by
      have := hT₀ (T : ℝ) hT k hk T rfl p hp h1 h2 t₀ S L h3
      simpa using this)
  have hcard : (Ico S (S + L)).card = L := by simp
  have hfilter : (Ico S (S + L)).filter (fun s => 2 * (quad A B C (t₀ + p * s) % p ^ 3) < p ^ 3) =
      (Ico S (S + L)).filter (fun s => ∀ j : Fin 1,
        Int.fract ((fun (s : ℕ) (_ : Fin 1) => (quad A B C (t₀ + p * s) : ℝ) / (p : ℝ) ^ 3) s j) < 1 / 2) := by
    refine Finset.filter_congr fun s _ => ?_
    rw [Fin.forall_fin_one]
    exact two_mul_mod_lt_iff _ _ _ hp.pos
  rw [hfilter]
  rw [hcard] at hb
  rw [pow_one] at hb
  exact hb

/-- Faithfulness check: the generic statement with `A = 6, B = 11, C = 3` is
`card_no_carry_three_le`. -/
theorem card_no_carry_three_le_of_quad {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ T₀ : ℝ, ∀ T : ℕ, T₀ ≤ T → ∀ p : ℕ, p.Prime → (T : ℝ) ^ (1 / 2 : ℝ) ≤ p →
      (p : ℝ) ≤ (T : ℝ) ^ (2 / 3 - η) → ∀ t₀ S L : ℕ, (T : ℝ) / (2 * p) ≤ L →
        (((Ico S (S + L)).filter fun s => 2 * (F (t₀ + p * s) % p ^ 3) < p ^ 3).card : ℝ)
          ≤ (1 / 2 + ε) * L := by
  rw [F_eq_quad]
  exact card_no_carry_three_le_quad 6 11 3 (by norm_num) hε hη

end Erdos727
