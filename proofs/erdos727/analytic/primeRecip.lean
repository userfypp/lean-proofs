module

public import proofs.erdos727.analytic.mertens
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.AbelSummation

/-!
# Ecuación (26) sin Mertens

`Σ_{X^α < p ≤ X^β} 1/p → log(β/α)` se deduce del teorema del número primo en la forma
`θ(x) ~ x` (`Chebyshev.isEquivalent_theta_id`, en Mathlib), por sumación de Abel con
pesos `log p` y la función `1/(t·log t)`:

`Σ_{y < p ≤ z} 1/p = θ(z)/(z log z) − θ(y)/(y log y) + ∫_y^z θ(t)·(1 + log t)/(t log t)² dt`,

y con `θ(t) = (1 + o(1))·t` la integral es `(1 + o(1))·log(log z/log y) + O(1/log y)`.
Así la hipótesis `MertensSecond` no hace falta para lo que usa la nota.
-/

@[expose] public section

namespace Proofs.Erdos727

open Filter Real Topology

/-- Weight `(1 + log t)/(t log t)²`, minus the derivative of `1/(t log t)`. -/
private noncomputable def wt (t : ℝ) : ℝ := (1 + log t) / (t * log t) ^ 2

private lemma hasDerivAt_inv_mul_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s : ℝ => (s * log s)⁻¹) (-wt t) t := by
  have ht0 : 0 < t := by linarith
  have hl : 0 < log t := Real.log_pos ht
  have h1 : HasDerivAt (fun s : ℝ => s * log s) (1 * log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')
  have h2 := h1.inv (by positivity)
  convert h2 using 1
  rw [wt, mul_inv_cancel₀ ht0.ne']
  ring

private lemma continuousOn_wt {y : ℝ} (hy : 1 < y) : ContinuousOn wt (Set.Ici y) := by
  intro t ht
  have ht1 : 1 < t := lt_of_lt_of_le hy ht
  have hl : 0 < log t := Real.log_pos ht1
  have : ContinuousAt wt t := by
    unfold wt
    have : t ≠ 0 := by linarith
    fun_prop (disch := positivity)
  exact this.continuousWithinAt


private lemma sum_cheb_eq (t : ℝ) :
    ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k.Prime then log (k : ℝ) else 0) = Chebyshev.theta t := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]

private lemma primeRecipSum_sub {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) :
    primeRecipSum z - primeRecipSum y =
      ∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊z⌋₊, (if k.Prime then (1 : ℝ) / k else 0) := by
  have hle : ⌊y⌋₊ ≤ ⌊z⌋₊ := Nat.floor_le_floor hyz
  have h := Finset.sum_Ioc_consecutive (fun k : ℕ => (if k.Prime then (1 : ℝ) / k else 0))
    (Nat.zero_le ⌊y⌋₊) hle
  have e : ∀ n : ℕ, primeRecipSum (n : ℝ) = ∑ k ∈ Finset.Ioc 0 n, (if k.Prime then (1 : ℝ) / k else 0) := by
    intro n
    rw [primeRecipSum, Nat.floor_natCast, Finset.sum_filter]
    have : Finset.Iic n = insert 0 (Finset.Ioc 0 n) := by
      ext k; simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [this, Finset.sum_insert (by simp)]
    simp
  have h0 : ∀ x : ℝ, 0 ≤ x → primeRecipSum x = primeRecipSum (⌊x⌋₊ : ℝ) := by
    intro x _
    simp [primeRecipSum]
  rw [h0 z (hy.trans hyz), h0 y hy, e, e, ← h]
  ring

private lemma abel_primeRecip {y z : ℝ} (hy : 1 < y) (hyz : y ≤ z) :
    primeRecipSum z - primeRecipSum y =
      Chebyshev.theta z / (z * log z) - Chebyshev.theta y / (y * log y) +
        ∫ t in Set.Ioc y z, wt t * Chebyshev.theta t := by
  have hy0 : 0 ≤ y := by linarith
  have hd : ∀ t ∈ Set.Icc y z, DifferentiableAt ℝ (fun s : ℝ => (s * log s)⁻¹) t :=
    fun t ht => (hasDerivAt_inv_mul_log (lt_of_lt_of_le hy ht.1)).differentiableAt
  have hder : ∀ t ∈ Set.Icc y z, deriv (fun s : ℝ => (s * log s)⁻¹) t = -wt t :=
    fun t ht => (hasDerivAt_inv_mul_log (lt_of_lt_of_le hy ht.1)).deriv
  have hint : MeasureTheory.IntegrableOn (deriv fun s : ℝ => (s * log s)⁻¹) (Set.Icc y z) := by
    have : MeasureTheory.IntegrableOn (fun t => -wt t) (Set.Icc y z) :=
      ((continuousOn_wt hy).mono Set.Icc_subset_Ici_self).neg.integrableOn_Icc
    exact this.congr_fun (fun t ht => (hder t ht).symm) measurableSet_Icc
  have h := sum_mul_eq_sub_sub_integral_mul (fun k : ℕ => if k.Prime then log (k : ℝ) else 0)
    hy0 hyz hd hint
  simp only [sum_cheb_eq] at h
  rw [primeRecipSum_sub hy0 hyz]
  have hs : ∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊z⌋₊, ((k : ℝ) * log k)⁻¹ * (if k.Prime then log (k : ℝ) else 0)
      = ∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊z⌋₊, (if k.Prime then (1 : ℝ) / k else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 2 ≤ k := by
      have := (Finset.mem_Ioc.1 hk).1
      have : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy.le)
      omega
    have hk2 : (1 : ℝ) < k := by exact_mod_cast hk1
    have hl : 0 < log (k : ℝ) := Real.log_pos hk2
    split_ifs
    · field_simp
    · simp
  have hI : ∫ t in Set.Ioc y z, deriv (fun s : ℝ => (s * log s)⁻¹) t * Chebyshev.theta t =
      -∫ t in Set.Ioc y z, wt t * Chebyshev.theta t := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [hder t (Set.Ioc_subset_Icc_self ht)]
    ring
  rw [hs, hI] at h
  rw [h]
  simp only [div_eq_inv_mul]
  ring

private lemma wt_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ wt t := by
  have hl : 0 < log t := Real.log_pos ht
  unfold wt
  positivity

/-- Primitive `log (log t) - 1/log t` of `wt t * t`. -/
private noncomputable def primG (t : ℝ) : ℝ := log (log t) - (log t)⁻¹

private lemma hasDerivAt_primG {t : ℝ} (ht : 1 < t) : HasDerivAt primG (wt t * t) t := by
  have ht0 : 0 < t := by linarith
  have hl : 0 < log t := Real.log_pos ht
  have h1 : HasDerivAt (fun s : ℝ => log s) t⁻¹ t := Real.hasDerivAt_log ht0.ne'
  have h2 := h1.log hl.ne'
  have h3 := h1.inv hl.ne'
  have h4 : HasDerivAt (fun s : ℝ => log (log s) - (log s)⁻¹) _ t := h2.sub h3
  unfold primG
  convert h4 using 1
  unfold wt
  field_simp
  ring

private lemma integral_wt_mul_id {y z : ℝ} (hy : 1 < y) (hyz : y ≤ z) :
    ∫ t in Set.Ioc y z, wt t * t = primG z - primG y := by
  rw [← intervalIntegral.integral_of_le hyz]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) ?_
  · rw [Set.uIcc_of_le hyz] at ht
    exact hasDerivAt_primG (lt_of_lt_of_le hy ht.1)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hyz]
    exact ((continuousOn_wt hy).mono Set.Icc_subset_Ici_self).mul continuousOn_id

private lemma integrableOn_wt_mul {y z : ℝ} (hy : 1 < y) {f : ℝ → ℝ}
    (hf : MeasureTheory.IntegrableOn f (Set.Icc y z)) :
    MeasureTheory.IntegrableOn (fun t => wt t * f t) (Set.Ioc y z) := by
  exact (hf.continuousOn_mul ((continuousOn_wt hy).mono Set.Icc_subset_Ici_self)
    isCompact_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma integrableOn_theta {y z : ℝ} (h : y ≤ z) :
    MeasureTheory.IntegrableOn Chebyshev.theta (Set.Icc y z) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le h).1
    (Chebyshev.theta_mono.intervalIntegrable (a := y) (b := z))

private lemma error_bound {t0 ε y z : ℝ} (ht0 : 1 < t0)
    (hθ : ∀ t ≥ t0, |Chebyshev.theta t - t| ≤ ε * t) (hy : t0 ≤ y) (hyz : y ≤ z) :
    |(∫ t in Set.Ioc y z, wt t * Chebyshev.theta t) - (primG z - primG y)| ≤
      ε * (primG z - primG y) := by
  have hy1 : 1 < y := lt_of_lt_of_le ht0 hy
  have hI1 := integrableOn_wt_mul hy1 (integrableOn_theta hyz)
  have hI2 : MeasureTheory.IntegrableOn (fun t => wt t * t) (Set.Ioc y z) :=
    integrableOn_wt_mul hy1 (f := id) (by
      exact continuousOn_id.integrableOn_Icc)
  rw [← integral_wt_mul_id hy1 hyz, ← MeasureTheory.integral_sub hI1 hI2]
  have hI3 : ∫ t in Set.Ioc y z, ε * (wt t * t) = ε * ∫ t in Set.Ioc y z, wt t * t :=
    MeasureTheory.integral_const_mul _ _
  rw [← hI3, ← Real.norm_eq_abs]
  refine MeasureTheory.norm_integral_le_of_norm_le (hI2.const_mul ε) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
  have ht1 : 1 < t := lt_of_lt_of_le hy1 ht.1.le
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_nonneg ht1)]
  have := hθ t (hy.trans ht.1.le)
  nlinarith [wt_nonneg ht1]

private lemma tendsto_theta_div_mul_log :
    Tendsto (fun t : ℝ => Chebyshev.theta t / (t * log t)) atTop (𝓝 0) := by
  have h := Chebyshev.tendsto_theta_div_atTop.div_atTop Real.tendsto_log_atTop
  refine h.congr fun t => ?_
  exact div_div _ _ _

private lemma eventually_theta_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ t0 : ℝ, 1 < t0 ∧ ∀ t ≥ t0, |Chebyshev.theta t - t| ≤ ε * t := by
  have h := (Metric.tendsto_nhds.1 Chebyshev.tendsto_theta_div_atTop) ε hε
  obtain ⟨t1, ht1⟩ := eventually_atTop.1 h
  refine ⟨max t1 2, by simp, fun t ht => ?_⟩
  have htp : 0 < t := by have := le_max_right t1 2; linarith
  have := ht1 t (le_trans (le_max_left _ _) ht)
  have e : Chebyshev.theta t / t - 1 = (Chebyshev.theta t - t) / t := by field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos htp, div_lt_iff₀ htp] at this
  simpa [mul_comm] using this.le

theorem tendsto_primeRecipSum_rpow' {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    Tendsto (fun X : ℝ => primeRecipSum (X ^ β) - primeRecipSum (X ^ α)) atTop
      (𝓝 (log (β / α))) := by
  have hβ : 0 < β := hα.trans hαβ
  have ha : Tendsto (fun X : ℝ => X ^ α) atTop atTop := tendsto_rpow_atTop hα
  have hb : Tendsto (fun X : ℝ => X ^ β) atTop atTop := tendsto_rpow_atTop hβ
  have hla : Tendsto (fun X : ℝ => log (X ^ α)) atTop atTop := Real.tendsto_log_atTop.comp ha
  have hlb : Tendsto (fun X : ℝ => log (X ^ β)) atTop atTop := Real.tendsto_log_atTop.comp hb
  have hC : 0 < log (β / α) := Real.log_pos (by rw [one_lt_div hα]; exact hαβ)
  -- the error term
  have herr : Tendsto (fun X : ℝ => (∫ t in Set.Ioc (X ^ α) (X ^ β), wt t * Chebyshev.theta t) -
      (primG (X ^ β) - primG (X ^ α))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    have hε : 0 < δ / (2 * (log (β / α) + 1)) := by positivity
    obtain ⟨t0, ht0, hθ⟩ := eventually_theta_bound hε
    filter_upwards [eventually_gt_atTop 1, ha.eventually_ge_atTop t0,
      hla.eventually_ge_atTop 1, hlb.eventually_gt_atTop 0] with X hX h1 h2 h3
    have hXp : 0 < X := by linarith
    have hyz : X ^ α ≤ X ^ β := Real.rpow_le_rpow_of_exponent_le hX.le hαβ.le
    have hb' := error_bound ht0 hθ h1 hyz
    have hdiff : primG (X ^ β) - primG (X ^ α) ≤ log (β / α) + 1 := by
      have hy1 : 1 < X ^ α := lt_of_lt_of_le ht0 h1
      have := (Real.log_pos hy1)
      have e : primG (X ^ β) - primG (X ^ α) =
          log (β / α) - (log (X ^ β))⁻¹ + (log (X ^ α))⁻¹ := by
        have hX0 : 0 < log X := Real.log_pos hX
        unfold primG
        rw [Real.log_rpow hXp, Real.log_rpow hXp, Real.log_mul hβ.ne' hX0.ne',
          Real.log_mul hα.ne' hX0.ne', Real.log_div hβ.ne' hα.ne']
        ring
      rw [e]
      have : (log (X ^ α))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
      have : 0 < (log (X ^ β))⁻¹ := inv_pos.2 h3
      linarith
    have hpos : 0 ≤ primG (X ^ β) - primG (X ^ α) := by
      rw [← integral_wt_mul_id (lt_of_lt_of_le ht0 h1) hyz]
      refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
      have ht1 : 1 < t := lt_trans (lt_of_lt_of_le ht0 h1) ht.1
      exact mul_nonneg (wt_nonneg ht1) (by linarith)
    rw [Real.dist_eq, sub_zero]
    calc _ ≤ _ := hb'
      _ ≤ δ / (2 * (log (β / α) + 1)) * (log (β / α) + 1) :=
          mul_le_mul_of_nonneg_left hdiff hε.le
      _ < δ := by
          field_simp
          linarith
  have hA : ∀ {u : ℝ → ℝ}, Tendsto u atTop atTop →
      Tendsto (fun X => Chebyshev.theta (u X) / (u X * log (u X))) atTop (𝓝 0) :=
    fun hu => tendsto_theta_div_mul_log.comp hu
  have hinv : ∀ {u : ℝ → ℝ}, Tendsto (fun X => log (u X)) atTop atTop →
      Tendsto (fun X => (log (u X))⁻¹) atTop (𝓝 0) :=
    fun hu => tendsto_inv_atTop_zero.comp hu
  have hsum := ((((hA hb).sub (hA ha)).add ((hinv hla).sub (hinv hlb))).add herr).add_const
    (log (β / α))
  simp only [sub_self, add_zero, zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 1, ha.eventually_gt_atTop 1,
    hlb.eventually_gt_atTop 0] with X hX h1 h3
  have hXp : 0 < X := by linarith
  have hyz : X ^ α ≤ X ^ β := Real.rpow_le_rpow_of_exponent_le hX.le hαβ.le
  have hX0 : 0 < log X := Real.log_pos hX
  rw [abel_primeRecip h1 hyz]
  have e : primG (X ^ β) - primG (X ^ α) =
      log (β / α) - (log (X ^ β))⁻¹ + (log (X ^ α))⁻¹ := by
    unfold primG
    rw [Real.log_rpow hXp, Real.log_rpow hXp, Real.log_mul hβ.ne' hX0.ne',
      Real.log_mul hα.ne' hX0.ne', Real.log_div hβ.ne' hα.ne']
    ring
  rw [e] at *
  ring

end Proofs.Erdos727

end
