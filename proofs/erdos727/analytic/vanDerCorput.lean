module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Test de la segunda derivada de van der Corput (fases cuadráticas)

Ecuación (16) de la nota candidata: si la fase `f(b) = α·b² + β·b` tiene segunda
derivada `λ = 2|α| > 0`, entonces en `L` enteros consecutivos
`|Σ e(f(b))| ≤ C·(L·√λ + 1/√λ)`, con `C` absoluta. Es el teorema 5.9 de Titchmarsh
(*The theory of the Riemann zeta-function*) en el caso cuadrático. No está en Mathlib
ni, que sepamos, en otro proyecto Lean. Entra como hipótesis, `QuadraticVdC`.
-/

@[expose] public section

namespace Proofs.Erdos727

open Finset Real

/-- `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [show (2 * π * Complex.I * x : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Cota trivial: `|Σ e(f(b))| ≤ L`. -/
theorem norm_sum_e_le (f : ℕ → ℝ) (N L : ℕ) :
    ‖∑ b ∈ Ico N (N + L), e (f b)‖ ≤ L := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_e]

/-- Test de la segunda derivada para fases cuadráticas. -/
def QuadraticVdC : Prop :=
  ∃ C > 0, ∀ (α β : ℝ) (N L : ℕ), α ≠ 0 →
    ‖∑ b ∈ Ico N (N + L), e (α * b ^ 2 + β * b)‖ ≤
      C * (L * √(2 * |α|) + 1 / √(2 * |α|))

end Proofs.Erdos727

end
