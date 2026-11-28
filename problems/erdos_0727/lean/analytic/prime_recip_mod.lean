module

public import problems.erdos_0727.lean.analytic.prime_sums
public import Mathlib.NumberTheory.LSeries.WeakPNT
public import Mathlib.NumberTheory.AbelSummation

/-!
# Mertens sums over primes in residue classes

If `θ_P(x) = Σ_{p ≤ x, p prime, P p} log p` satisfies `θ_P(x)/x → c`, then
`Σ_{X^α < p ≤ X^β, P p} 1/p → c·log(β/α)`. This is the proof of
`tendsto_primeRecipSum_rpow'` (Abel summation with weights `log p`) run with `θ_P`
in place of `θ`. With `P p := p % q ∈ R` and the prime number theorem in progressions
(`tendsto_sum_log_prime_modEq_div_atTop`, `c = |R|/φ(q)`) this gives
`sum_primes_Ioc_rpow_mod_le`, the analogue of `sum_primes_Ioc_rpow_le`.
-/

@[expose] public section

namespace Erdos727

open Finset Filter Real Topology
open scoped Nat

/-- Weight `(1 + log t)/(t log t)²`, minus the derivative of `1/(t log t)`. -/
private noncomputable def wtM (t : ℝ) : ℝ := (1 + log t) / (t * log t) ^ 2

private lemma hasDerivAt_inv_mul_logM {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun s : ℝ => (s * log s)⁻¹) (-wtM t) t := by
  have ht0 : 0 < t := by linarith
  have hl : 0 < log t := Real.log_pos ht
  have h1 : HasDerivAt (fun s : ℝ => s * log s) (1 * log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0.ne')
  have h2 := h1.inv (by positivity)
  convert h2 using 1
  rw [wtM, mul_inv_cancel₀ ht0.ne']
  ring

private lemma continuousOn_wtM {y : ℝ} (hy : 1 < y) : ContinuousOn wtM (Set.Ici y) := by
  intro t ht
  have ht1 : 1 < t := lt_of_lt_of_le hy ht
  have hl : 0 < log t := Real.log_pos ht1
  have : ContinuousAt wtM t := by
    unfold wtM
    have : t ≠ 0 := by linarith
    fun_prop (disch := positivity)
  exact this.continuousWithinAt

private lemma wtM_nonneg {t : ℝ} (ht : 1 < t) : 0 ≤ wtM t := by
  have hl : 0 < log t := Real.log_pos ht
  unfold wtM
  positivity

/-- Primitive `log (log t) - 1/log t` of `wtM t * t`. -/
private noncomputable def primGM (t : ℝ) : ℝ := log (log t) - (log t)⁻¹

private lemma hasDerivAt_primGM {t : ℝ} (ht : 1 < t) : HasDerivAt primGM (wtM t * t) t := by
  have ht0 : 0 < t := by linarith
  have hl : 0 < log t := Real.log_pos ht
  have h1 : HasDerivAt (fun s : ℝ => log s) t⁻¹ t := Real.hasDerivAt_log ht0.ne'
  have h2 := h1.log hl.ne'
  have h3 := h1.inv hl.ne'
  have h4 : HasDerivAt (fun s : ℝ => log (log s) - (log s)⁻¹) _ t := h2.sub h3
  unfold primGM
  convert h4 using 1
  unfold wtM
  field_simp
  ring

private lemma integral_wtM_mul_id {y z : ℝ} (hy : 1 < y) (hyz : y ≤ z) :
    ∫ t in Set.Ioc y z, wtM t * t = primGM z - primGM y := by
  rw [← intervalIntegral.integral_of_le hyz]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_) ?_
  · rw [Set.uIcc_of_le hyz] at ht
    exact hasDerivAt_primGM (lt_of_lt_of_le hy ht.1)
  · refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hyz]
    exact ((continuousOn_wtM hy).mono Set.Icc_subset_Ici_self).mul continuousOn_id

private lemma integrableOn_wtM_mul {y z : ℝ} (hy : 1 < y) {f : ℝ → ℝ}
    (hf : MeasureTheory.IntegrableOn f (Set.Icc y z)) :
    MeasureTheory.IntegrableOn (fun t => wtM t * f t) (Set.Ioc y z) :=
  (hf.continuousOn_mul ((continuousOn_wtM hy).mono Set.Icc_subset_Ici_self)
    isCompact_Icc).mono_set Set.Ioc_subset_Icc_self

/-- `θ_P(t) = Σ_{p ≤ t, p prime, P p} log p`. -/
private noncomputable def thetaP (P : ℕ → Prop) [DecidablePred P] (t : ℝ) : ℝ :=
  ∑ p ∈ Ioc 0 ⌊t⌋₊ with p.Prime ∧ P p, log p

private lemma thetaP_mono (P : ℕ → Prop) [DecidablePred P] : Monotone (thetaP P) := by
  intro x y hxy
  unfold thetaP
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => ?_
  · intro p hp
    simp only [mem_filter, mem_Ioc] at hp ⊢
    exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_le_floor hxy)⟩, hp.2⟩
  · simp only [mem_filter, mem_Ioc] at hp
    exact Real.log_nonneg (by exact_mod_cast hp.1.1)

private lemma integrableOn_thetaP (P : ℕ → Prop) [DecidablePred P] {y z : ℝ} (h : y ≤ z) :
    MeasureTheory.IntegrableOn (thetaP P) (Set.Icc y z) :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le h).1
    ((thetaP_mono P).intervalIntegrable (a := y) (b := z))

private lemma sum_thetaP_eq (P : ℕ → Prop) [DecidablePred P] (t : ℝ) :
    ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k.Prime ∧ P k then log (k : ℝ) else 0) = thetaP P t := by
  unfold thetaP
  rw [← Finset.sum_filter]
  have : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Ioc 0 ⌊t⌋₊) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [this, Finset.filter_insert]
  simp only [Nat.not_prime_zero, false_and, ite_false]

private lemma abel_primeRecipP (P : ℕ → Prop) [DecidablePred P] {y z : ℝ} (hy : 1 < y)
    (hyz : y ≤ z) :
    ∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊z⌋₊, (if k.Prime ∧ P k then (1 : ℝ) / k else 0) =
      thetaP P z / (z * log z) - thetaP P y / (y * log y) +
        ∫ t in Set.Ioc y z, wtM t * thetaP P t := by
  have hy0 : 0 ≤ y := by linarith
  have hd : ∀ t ∈ Set.Icc y z, DifferentiableAt ℝ (fun s : ℝ => (s * log s)⁻¹) t :=
    fun t ht => (hasDerivAt_inv_mul_logM (lt_of_lt_of_le hy ht.1)).differentiableAt
  have hder : ∀ t ∈ Set.Icc y z, deriv (fun s : ℝ => (s * log s)⁻¹) t = -wtM t :=
    fun t ht => (hasDerivAt_inv_mul_logM (lt_of_lt_of_le hy ht.1)).deriv
  have hint : MeasureTheory.IntegrableOn (deriv fun s : ℝ => (s * log s)⁻¹) (Set.Icc y z) := by
    have : MeasureTheory.IntegrableOn (fun t => -wtM t) (Set.Icc y z) :=
      ((continuousOn_wtM hy).mono Set.Icc_subset_Ici_self).neg.integrableOn_Icc
    exact this.congr_fun (fun t ht => (hder t ht).symm) measurableSet_Icc
  have h := sum_mul_eq_sub_sub_integral_mul
    (fun k : ℕ => if k.Prime ∧ P k then log (k : ℝ) else 0) hy0 hyz hd hint
  simp only [sum_thetaP_eq] at h
  have hs : ∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊z⌋₊,
      ((k : ℝ) * log k)⁻¹ * (if k.Prime ∧ P k then log (k : ℝ) else 0)
      = ∑ k ∈ Finset.Ioc ⌊y⌋₊ ⌊z⌋₊, (if k.Prime ∧ P k then (1 : ℝ) / k else 0) := by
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
  have hI : ∫ t in Set.Ioc y z, deriv (fun s : ℝ => (s * log s)⁻¹) t * thetaP P t =
      -∫ t in Set.Ioc y z, wtM t * thetaP P t := by
    rw [← MeasureTheory.integral_neg]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [hder t (Set.Ioc_subset_Icc_self ht)]
    ring
  rw [hs, hI] at h
  rw [h]
  simp only [div_eq_inv_mul]
  ring

private lemma error_boundP (P : ℕ → Prop) [DecidablePred P] {c t0 ε y z : ℝ} (ht0 : 1 < t0)
    (hθ : ∀ t ≥ t0, |thetaP P t - c * t| ≤ ε * t) (hy : t0 ≤ y) (hyz : y ≤ z) :
    |(∫ t in Set.Ioc y z, wtM t * thetaP P t) - c * (primGM z - primGM y)| ≤
      ε * (primGM z - primGM y) := by
  have hy1 : 1 < y := lt_of_lt_of_le ht0 hy
  have hI1 := integrableOn_wtM_mul hy1 (integrableOn_thetaP P hyz)
  have hI2 : MeasureTheory.IntegrableOn (fun t => wtM t * t) (Set.Ioc y z) :=
    integrableOn_wtM_mul hy1 (f := id) (by exact continuousOn_id.integrableOn_Icc)
  rw [← integral_wtM_mul_id hy1 hyz, ← MeasureTheory.integral_const_mul,
    ← MeasureTheory.integral_sub hI1 (hI2.const_mul c)]
  have hI3 : ∫ t in Set.Ioc y z, ε * (wtM t * t) = ε * ∫ t in Set.Ioc y z, wtM t * t :=
    MeasureTheory.integral_const_mul _ _
  rw [← hI3, ← Real.norm_eq_abs]
  refine MeasureTheory.norm_integral_le_of_norm_le (hI2.const_mul ε) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
  have ht1 : 1 < t := lt_of_lt_of_le hy1 ht.1.le
  have e : wtM t * thetaP P t - c * (wtM t * t) = wtM t * (thetaP P t - c * t) := by ring
  rw [e, Real.norm_eq_abs, abs_mul, abs_of_nonneg (wtM_nonneg ht1)]
  have := hθ t (hy.trans ht.1.le)
  nlinarith [wtM_nonneg ht1]

theorem tendsto_sum_inv_primes_filter_rpow (P : ℕ → Prop) [DecidablePred P] {c : ℝ}
    (hθ : Tendsto (fun x : ℝ => (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ P p, log p) / x) atTop (𝓝 c))
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    Tendsto (fun X : ℝ => ∑ p ∈ Ioc ⌊X ^ α⌋₊ ⌊X ^ β⌋₊ with p.Prime ∧ P p, (1 : ℝ) / p) atTop
      (𝓝 (c * log (β / α))) := by
  have hθ' : Tendsto (fun x : ℝ => thetaP P x / x) atTop (𝓝 c) := hθ
  have hβ : 0 < β := hα.trans hαβ
  have ha : Tendsto (fun X : ℝ => X ^ α) atTop atTop := tendsto_rpow_atTop hα
  have hb : Tendsto (fun X : ℝ => X ^ β) atTop atTop := tendsto_rpow_atTop hβ
  have hla : Tendsto (fun X : ℝ => log (X ^ α)) atTop atTop := Real.tendsto_log_atTop.comp ha
  have hlb : Tendsto (fun X : ℝ => log (X ^ β)) atTop atTop := Real.tendsto_log_atTop.comp hb
  have hbound : ∀ ε : ℝ, 0 < ε → ∃ t0 : ℝ, 1 < t0 ∧ ∀ t ≥ t0, |thetaP P t - c * t| ≤ ε * t := by
    intro ε hε
    obtain ⟨t1, ht1⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hθ') ε hε)
    refine ⟨max t1 2, by simp, fun t ht => ?_⟩
    have htp : 0 < t := by have := le_max_right t1 2; linarith
    have := ht1 t (le_trans (le_max_left _ _) ht)
    have e : thetaP P t / t - c = (thetaP P t - c * t) / t := by field_simp
    rw [Real.dist_eq, e, abs_div, abs_of_pos htp, div_lt_iff₀ htp] at this
    simpa [mul_comm] using this.le
  have herr : Tendsto (fun X : ℝ => (∫ t in Set.Ioc (X ^ α) (X ^ β), wtM t * thetaP P t) -
      c * (primGM (X ^ β) - primGM (X ^ α))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    have hε : 0 < δ / (2 * (log (β / α) + 1)) := by
      have : 0 < log (β / α) := Real.log_pos (by rw [one_lt_div hα]; exact hαβ)
      positivity
    obtain ⟨t0, ht0, hθb⟩ := hbound _ hε
    filter_upwards [eventually_gt_atTop 1, ha.eventually_ge_atTop t0,
      hla.eventually_ge_atTop 1, hlb.eventually_gt_atTop 0] with X hX h1 h2 h3
    have hXp : 0 < X := by linarith
    have hyz : X ^ α ≤ X ^ β := Real.rpow_le_rpow_of_exponent_le hX.le hαβ.le
    have hb' := error_boundP P ht0 hθb h1 hyz
    have hC : 0 < log (β / α) := Real.log_pos (by rw [one_lt_div hα]; exact hαβ)
    have hdiff : primGM (X ^ β) - primGM (X ^ α) ≤ log (β / α) + 1 := by
      have hy1 : 1 < X ^ α := lt_of_lt_of_le ht0 h1
      have := (Real.log_pos hy1)
      have e : primGM (X ^ β) - primGM (X ^ α) =
          log (β / α) - (log (X ^ β))⁻¹ + (log (X ^ α))⁻¹ := by
        have hX0 : 0 < log X := Real.log_pos hX
        unfold primGM
        rw [Real.log_rpow hXp, Real.log_rpow hXp, Real.log_mul hβ.ne' hX0.ne',
          Real.log_mul hα.ne' hX0.ne', Real.log_div hβ.ne' hα.ne']
        ring
      rw [e]
      have : (log (X ^ α))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h2
      have : 0 < (log (X ^ β))⁻¹ := inv_pos.2 h3
      linarith
    have hpos : 0 ≤ primGM (X ^ β) - primGM (X ^ α) := by
      rw [← integral_wtM_mul_id (lt_of_lt_of_le ht0 h1) hyz]
      refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
      have ht1 : 1 < t := lt_trans (lt_of_lt_of_le ht0 h1) ht.1
      exact mul_nonneg (wtM_nonneg ht1) (by linarith)
    rw [Real.dist_eq, sub_zero]
    calc _ ≤ _ := hb'
      _ ≤ δ / (2 * (log (β / α) + 1)) * (log (β / α) + 1) :=
          mul_le_mul_of_nonneg_left hdiff hε.le
      _ < δ := by
          field_simp
          linarith
  have hA : ∀ {u : ℝ → ℝ}, Tendsto u atTop atTop →
      Tendsto (fun X => thetaP P (u X) / (u X * log (u X))) atTop (𝓝 0) := by
    intro u hu
    have h := (hθ'.comp hu).mul (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hu))
    rw [mul_zero] at h
    refine h.congr fun X => ?_
    simp only [Function.comp]
    rw [div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]
  have hinv : ∀ {u : ℝ → ℝ}, Tendsto (fun X => log (u X)) atTop atTop →
      Tendsto (fun X => (log (u X))⁻¹) atTop (𝓝 0) :=
    fun hu => tendsto_inv_atTop_zero.comp hu
  have hsum := ((((hA hb).sub (hA ha)).add ((((hinv hla).sub (hinv hlb)).const_mul c))).add
    herr).add_const (c * log (β / α))
  simp only [sub_self, add_zero, zero_add, mul_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop 1, ha.eventually_gt_atTop 1] with X hX h1
  have hXp : 0 < X := by linarith
  have hyz : X ^ α ≤ X ^ β := Real.rpow_le_rpow_of_exponent_le hX.le hαβ.le
  have hX0 : 0 < log X := Real.log_pos hX
  rw [Finset.sum_filter, abel_primeRecipP P h1 hyz]
  have e : primGM (X ^ β) - primGM (X ^ α) =
      log (β / α) - (log (X ^ β))⁻¹ + (log (X ^ α))⁻¹ := by
    unfold primGM
    rw [Real.log_rpow hXp, Real.log_rpow hXp, Real.log_mul hβ.ne' hX0.ne',
      Real.log_mul hα.ne' hX0.ne', Real.log_div hβ.ne' hα.ne']
    ring
  rw [e]
  ring

theorem sum_primes_Ioc_rpow_mod_le {q : ℕ} [NeZero q] (R : Finset ℕ)
    (hR : ∀ r ∈ R, r.Coprime q ∧ r < q)
    {α β ε : ℝ} (hα : 0 < α) (hαβ : α < β) (hβ : β ≤ 1) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∑ p ∈ Ioc ⌊(T:ℝ) ^ α⌋₊ ⌊(T:ℝ) ^ β⌋₊ with p.Prime ∧ p % q ∈ R,
      ((T / p + 1 : ℕ) : ℝ) ≤ (R.card * log (β / α) / φ q + ε) * T := by
  -- the PNT in progressions, summed over `R`
  have hθ : Tendsto (fun x : ℝ =>
      (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ p % q ∈ R, log p) / x) atTop
      (𝓝 ((R.card : ℝ) / φ q)) := by
    have hs := tendsto_finsetSum R fun r hr =>
      Chebyshev.tendsto_sum_log_prime_modEq_div_atTop (q := q) (hR r hr).1
    simp only [Finset.sum_const, nsmul_eq_mul] at hs
    rw [← div_eq_mul_inv] at hs
    refine hs.congr fun x => ?_
    rw [← Finset.sum_div]
    congr 1
    rw [← Finset.sum_fiberwise_of_maps_to (s := Ioc 0 ⌊x⌋₊ |>.filter fun p => p.Prime ∧ p % q ∈ R)
      (t := R) (g := fun p => p % q) (fun p hp => by simp only [mem_filter] at hp; exact hp.2.2)]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
    have hr' : r % q = r := Nat.mod_eq_of_lt (hR r hr).2
    unfold Nat.ModEq
    rw [hr']
    constructor
    · rintro ⟨hp, h⟩; exact ⟨⟨hp, h ▸ hr⟩, h⟩
    · rintro ⟨hp, h⟩; exact ⟨hp.1, h⟩
  have hm := (tendsto_sum_inv_primes_filter_rpow (fun p => p % q ∈ R) hθ hα hαβ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 : ∀ᶠ T : ℕ in atTop,
      ∑ p ∈ Ioc ⌊(T:ℝ) ^ α⌋₊ ⌊(T:ℝ) ^ β⌋₊ with p.Prime ∧ p % q ∈ R, (1 : ℝ) / p <
        (R.card : ℝ) / φ q * log (β / α) + ε / 2 :=
    hm.eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ T : ℕ in atTop, (Nat.primeCounting T : ℝ) / T < ε / 2 :=
    tendsto_primeCounting_div.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1, h2, eventually_ge_atTop 1] with T hT1 hT2 hT
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hbT : (T : ℝ) ^ β ≤ T := by
    simpa using Real.rpow_le_rpow_of_exponent_le hT' hβ
  have hfl : ⌊(T : ℝ) ^ β⌋₊ ≤ T := by
    exact_mod_cast (Nat.floor_le_floor hbT).trans (by simp)
  have hπ : (Nat.primeCounting ⌊(T : ℝ) ^ β⌋₊ : ℝ) ≤ Nat.primeCounting T := by
    exact_mod_cast Nat.monotone_primeCounting hfl
  have hπ2 : (Nat.primeCounting T : ℝ) ≤ ε / 2 * T := by
    exact ((div_lt_iff₀ hTpos).1 hT2).le
  have hcard : ((((Ioc ⌊(T:ℝ) ^ α⌋₊ ⌊(T:ℝ) ^ β⌋₊).filter fun p => p.Prime ∧ p % q ∈ R).card : ℕ) : ℝ)
      ≤ Nat.primeCounting ⌊(T : ℝ) ^ β⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast Finset.card_le_card (fun p hp => by
      rw [Nat.mem_primesLE]
      simp only [mem_filter, mem_Ioc] at hp
      exact ⟨hp.1.2, hp.2.1⟩)
  have hle : ∑ p ∈ Ioc ⌊(T:ℝ) ^ α⌋₊ ⌊(T:ℝ) ^ β⌋₊ with p.Prime ∧ p % q ∈ R,
      ((T / p + 1 : ℕ) : ℝ) ≤ ∑ p ∈ Ioc ⌊(T:ℝ) ^ α⌋₊ ⌊(T:ℝ) ^ β⌋₊ with p.Prime ∧ p % q ∈ R,
        ((T : ℝ) * (1 / p) + 1) := by
    refine sum_le_sum fun p _ => ?_
    have : ((T / p : ℕ) : ℝ) ≤ (T : ℝ) / p := Nat.cast_div_le
    push_cast
    rw [mul_one_div]; linarith
  rw [sum_add_distrib, ← mul_sum] at hle
  simp only [sum_const, nsmul_eq_mul, mul_one] at hle
  have hmul : (T : ℝ) * ∑ p ∈ Ioc ⌊(T:ℝ) ^ α⌋₊ ⌊(T:ℝ) ^ β⌋₊ with p.Prime ∧ p % q ∈ R,
      (1 : ℝ) / p ≤ T * ((R.card : ℝ) / φ q * log (β / α) + ε / 2) :=
    mul_le_mul_of_nonneg_left hT1.le hTpos.le
  have e : (R.card : ℝ) * log (β / α) / φ q = (R.card : ℝ) / φ q * log (β / α) := by ring
  rw [e]
  nlinarith

end Erdos727

end
