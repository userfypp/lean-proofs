module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Segundo teorema de Mertens

`Σ_{p ≤ x} 1/p = log log x + M + o(1)`. No está en Mathlib. Está demostrado sin `sorry`
en PrimeNumberTheoremAnd (`Real.sum_prime_div_eq` y `Real.E₂p.bound'`, en
`PrimeNumberTheoremAnd/IEANTN/Mertens.lean`), con la misma versión de Lean pero otra
revisión de Mathlib. La cadena principal ya no usa `MertensSecond`; la ecuación (26) se obtiene en
`primeRecip.lean` a partir del PNT de Mathlib.

La nota candidata usa la consecuencia (26): `Σ_{X^α < p ≤ X^β} 1/p → log(β/α)`.
-/

@[expose] public section

namespace Proofs.Erdos727

open Filter Finset Real Topology

/-- Suma de `1/p` sobre los primos `p ≤ x`. -/
noncomputable def primeRecipSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p

/-- Segundo teorema de Mertens. -/
def MertensSecond : Prop :=
  ∃ M : ℝ, Tendsto (fun x => primeRecipSum x - log (log x)) atTop (𝓝 M)

/-- Ecuación (26) de la nota, a partir de Mertens. -/
theorem tendsto_primeRecipSum_rpow (hM : MertensSecond) {α β : ℝ} (hα : 0 < α)
    (hαβ : α < β) :
    Tendsto (fun X : ℝ => primeRecipSum (X ^ β) - primeRecipSum (X ^ α)) atTop
      (𝓝 (log (β / α))) := by
  obtain ⟨M, hM⟩ := hM
  have hβ : 0 < β := hα.trans hαβ
  have ha : Tendsto (fun X : ℝ => X ^ α) atTop atTop := tendsto_rpow_atTop hα
  have hb : Tendsto (fun X : ℝ => X ^ β) atTop atTop := tendsto_rpow_atTop hβ
  have h := (hM.comp hb).sub (hM.comp ha)
  have h' := h.add_const (log β - log α)
  rw [show log (β / α) = M - M + (log β - log α) by rw [Real.log_div hβ.ne' hα.ne']; ring]
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with X hX
  have hX0 : 0 < log X := Real.log_pos hX
  have hXp : 0 < X := by linarith
  simp only [Function.comp]
  rw [Real.log_rpow hXp, Real.log_rpow hXp, Real.log_mul hβ.ne' hX0.ne',
    Real.log_mul hα.ne' hX0.ne']
  ring

end Proofs.Erdos727

end
