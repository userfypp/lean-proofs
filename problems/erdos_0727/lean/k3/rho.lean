module

public import problems.erdos_0727.lean.rho

/-!
# Erdős #727, k = 3: the constant ρ

`ρ = 1 − (5/6)·(½·log 3) − 6·Σ_{J ≥ 4} 2^(1−J)·log((J+1)/J) ≈ 0.2550`. The bad residue
classes of `badShare` have total share `5/6` and each costs `½·log 3`; the six forms
contribute the sum over the bands. We prove `ρ > 0`, with `log 3 < 3/2` and
`Σ ≤ 1/16`: `1 − 5/8 − 3/8 = 0` and the first inequality is strict.
-/

@[expose] public section

namespace Erdos727.K3

open Real Erdos727

noncomputable def rho : ℝ := 1 - 5 / 6 * (Real.log 3 / 2) - 6 * ∑' j : ℕ, rhoTerm j

theorem rho_pos : 0 < rho := by
  have := tsum_rhoTerm_le
  have := log_three_lt
  unfold rho
  linarith

end Erdos727.K3

end
