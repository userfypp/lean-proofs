module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Van der Corput second-derivative test (quadratic phases)

Equation (16) of the candidate note: if the phase `f(b) = α·b² + β·b` has second
derivative `λ = 2|α| > 0`, then over `L` consecutive integers
`|Σ e(f(b))| ≤ C·(L·√λ + 1/√λ)`, with `C` absolute. This is Titchmarsh's Theorem 5.9
(*The theory of the Riemann zeta-function*) in the quadratic case. It is not in Mathlib
nor, as far as we know, in any other Lean project. Here we only define `e` and the trivial
bound; `weyl_sum.lean` proves a version with a `√log` loss, enough for Lemma 3.
-/

@[expose] public section

namespace Erdos727

open Finset Real

/-- `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

theorem norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  rw [show (2 * π * Complex.I * x : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Trivial bound: `|Σ e(f(b))| ≤ L`. -/
theorem norm_sum_e_le (f : ℕ → ℝ) (N L : ℕ) :
    ‖∑ b ∈ Ico N (N + L), e (f b)‖ ≤ L := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_e]

end Erdos727

end
