module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Erdős #727, k = 2: la constante ρ

`ρ = 1 − ½·log 3 − 4·Σ_{J ≥ 4} 2^(1−J)·log((J+1)/J) ≈ 0,2592`, la proporción mínima de
`t` buenos que afirma la nota candidata. Aquí solo se demuestra que `ρ > 0`, con el mismo
argumento que la nota: `log((J+1)/J) ≤ 1/4` para `J ≥ 4`, así que la suma es `≤ 1/4`.
El índice `j = J − 4` evita restas en `ℕ`.
-/

@[expose] public section

namespace Proofs.Erdos727

open Real

/-- Término `j`-ésimo de la suma, con `J = j + 4`: `2^(1−J)·log((J+1)/J)`. -/
noncomputable def rhoTerm (j : ℕ) : ℝ := (1 / 2) ^ (j + 3) * log ((j + 5) / (j + 4))

noncomputable def rho : ℝ := 1 - log 3 / 2 - 4 * ∑' j : ℕ, rhoTerm j

private lemma rhoTerm_nonneg (j : ℕ) : 0 ≤ rhoTerm j := by
  unfold rhoTerm
  refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma rhoTerm_le (j : ℕ) : rhoTerm j ≤ (1 / 2) ^ (j + 3) * (1 / 4) := by
  unfold rhoTerm
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : log (((j : ℝ) + 5) / (j + 4)) ≤ ((j : ℝ) + 5) / (j + 4) - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have h2 : ((j : ℝ) + 5) / (j + 4) - 1 ≤ 1 / 4 := by
    rw [show ((j : ℝ) + 5) / (j + 4) - 1 = 1 / (j + 4) by field_simp; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  linarith

private lemma summable_rhoBound : Summable fun j : ℕ => (1 / 2 : ℝ) ^ (j + 3) * (1 / 4) := by
  have : Summable fun j : ℕ => (1 / 2 : ℝ) ^ j := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine (this.mul_left (1 / 8 * (1 / 4))).congr fun j => ?_
  rw [pow_add]; norm_num; ring

private lemma tsum_rhoBound : ∑' j : ℕ, (1 / 2 : ℝ) ^ (j + 3) * (1 / 4) = 1 / 16 := by
  have : ∀ j : ℕ, (1 / 2 : ℝ) ^ (j + 3) * (1 / 4) = (1 / 8 * (1 / 4)) * (1 / 2) ^ j := by
    intro j; rw [pow_add]; ring
  simp_rw [this]
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem summable_rhoTerm : Summable rhoTerm :=
  Summable.of_nonneg_of_le rhoTerm_nonneg rhoTerm_le summable_rhoBound

theorem tsum_rhoTerm_le : ∑' j : ℕ, rhoTerm j ≤ 1 / 16 := by
  rw [← tsum_rhoBound]
  exact Summable.tsum_le_tsum rhoTerm_le summable_rhoTerm summable_rhoBound

theorem log_three_lt : log 3 < 3 / 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h2 := Real.add_one_lt_exp (show (1 / 2 : ℝ) ≠ 0 by norm_num)
  have : Real.exp (3 / 2) = Real.exp (1 / 2) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [this]
  nlinarith [sq_nonneg (Real.exp (1 / 2))]

theorem rho_pos : 0 < rho := by
  have := tsum_rhoTerm_le
  have := log_three_lt
  unfold rho
  linarith

end Proofs.Erdos727

end
