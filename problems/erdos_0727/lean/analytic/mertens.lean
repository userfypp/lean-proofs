module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Mertens' second theorem

`Σ_{p ≤ x} 1/p = log log x + M + o(1)`. Not in Mathlib. It is proved without `sorry` in
PrimeNumberTheoremAnd (`Real.sum_prime_div_eq` and `Real.E₂p.bound'`, in
`PrimeNumberTheoremAnd/IEANTN/Mertens.lean`), with the same Lean version but a different
Mathlib revision. The main chain no longer uses `MertensSecond`; equation (26) is obtained
in `prime_recip.lean` from Mathlib's PNT.

The candidate note uses the consequence (26): `Σ_{X^α < p ≤ X^β} 1/p → log(β/α)`.
-/

@[expose] public section

namespace Erdos727

open Filter Finset Real Topology

/-- Sum of `1/p` over the primes `p ≤ x`. -/
noncomputable def primeRecipSum (x : ℝ) : ℝ :=
  ∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / p

/-- Mertens' second theorem. -/
def MertensSecond : Prop :=
  ∃ M : ℝ, Tendsto (fun x => primeRecipSum x - log (log x)) atTop (𝓝 M)

/-- Equation (26) of the note, from Mertens. -/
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

end Erdos727

end
