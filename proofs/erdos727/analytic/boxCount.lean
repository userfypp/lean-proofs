module

public import proofs.erdos727.analytic.vanDerCorput
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# De sumas exponenciales a conteo en cajas

Versión cuantitativa del criterio de Weyl, solo la cota superior que usa la nota (22):
si las sumas `Σ_b e(k·x_b)` son pequeñas para un conjunto finito de frecuencias `k ≠ 0`,
la proporción de `b` con todas las coordenadas de `x_b` en `[0, 1/2)` módulo 1 es como
mucho `2^(−d) + ε`. La cota es uniforme: no depende de `B` ni de `x`.

La prueba usa un polinomio trigonométrico real `g ≥ 0` que mayora la indicatriz de
`[0, 1/2)` módulo 1 con media `≤ 1/2 + ε` (`exists_trig_majorant`), y el producto
`g(y_1)⋯g(y_d)` como mayorante de la caja.
-/

@[expose] public section

namespace Proofs.Erdos727

open Finset Real

/-- `Σ_{|k| ≤ K} c_k·e(k·y)`. -/
noncomputable def trigPoly (K : ℕ) (c : ℤ → ℂ) (y : ℝ) : ℂ :=
  ∑ k ∈ Icc (-(K : ℤ)) K, c k * e (k * y)

theorem approxPeriodic {φ : ℝ → ℝ} (hc : Continuous φ) (hp : Function.Periodic φ 1)
    {η : ℝ} (hη : 0 < η) : ∃ (N : ℕ) (a : ℤ → ℂ), ∀ y : ℝ,
      ‖(φ y : ℂ) - ∑ k ∈ Icc (-(N : ℤ)) N, a k * e (k * y)‖ ≤ η := by
  let f : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨fun z => ((hp.lift z : ℝ) : ℂ), by
      refine Complex.continuous_ofReal.comp ?_
      exact isQuotientMap_quotient_mk'.continuous_iff.2 hc⟩
  have hf : f ∈ (Submodule.span ℂ (Set.range (@fourier (1 : ℝ)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hf
  obtain ⟨g, hg, hfg⟩ := hf η hη
  rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hg
  obtain ⟨l, rfl⟩ := hg
  refine ⟨l.support.sup Int.natAbs, l, fun y => ?_⟩
  have h1 := ContinuousMap.dist_apply_le_dist (f := f) (g := l.sum fun i a => a • fourier i) (y : AddCircle (1:ℝ))
  rw [dist_eq_norm] at h1
  have h2 : (l.sum fun i a => a • fourier i) (y : AddCircle (1:ℝ)) =
      ∑ k ∈ Icc (-((l.support.sup Int.natAbs : ℕ) : ℤ)) (l.support.sup Int.natAbs : ℕ), l k * e (k * y) := by
    rw [Finsupp.sum_of_support_subset l (s := Icc (-((l.support.sup Int.natAbs : ℕ) : ℤ)) (l.support.sup Int.natAbs : ℕ))]
    · simp [ContinuousMap.sum_apply, e]
      simp only [mul_assoc]
    · intro k hk
      have := Finset.le_sup (f := Int.natAbs) hk
      simp only [mem_Icc]; omega
    · intro i _; exact zero_smul ℂ (fourier i : C(AddCircle (1:ℝ), ℂ))
  have h3 : f (y : AddCircle (1:ℝ)) = (φ y : ℂ) := by
    simp [f, Function.Periodic.lift_coe]
  rw [h2, h3] at h1
  exact h1.trans (le_of_lt hfg)
theorem sin_two_pi_ge {t δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ t) (h2 : t ≤ 1 / 2 - δ) :
    4 * δ ≤ Real.sin (2 * π * t) := by
  have hπ := Real.pi_pos
  have key : ∀ u : ℝ, δ ≤ u → u ≤ 1 / 4 → 4 * δ ≤ Real.sin (2 * π * u) := by
    intro u hu1 hu2
    have := Real.mul_le_sin (x := 2 * π * u) (by have h0 : 0 ≤ u := (by linarith); positivity) (by nlinarith)
    have h3 : 2 / π * (2 * π * u) = 4 * u := by field_simp; ring
    linarith
  rcases le_total t (1 / 4) with h | h
  · exact key t h1 h
  · have := key (1 / 2 - t) (by linarith) (by linarith)
    have e : Real.sin (2 * π * (1 / 2 - t)) = Real.sin (2 * π * t) := by
      rw [show 2 * π * (1 / 2 - t) = π - 2 * π * t by ring, Real.sin_pi_sub]
    linarith

theorem exists_cutoff {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ∃ φ : ℝ → ℝ, Continuous φ ∧ Function.Periodic φ 1 ∧ (∀ y, 0 ≤ φ y ∧ φ y ≤ 1) ∧
      (∀ y, Int.fract y < 1 / 2 → φ y = 1) ∧ ∫ y in (0 : ℝ)..1, φ y ≤ 1 / 2 + 2 * δ := by
  have hπ := Real.pi_pos
  set φ : ℝ → ℝ := fun y => max 0 (min 1 (1 + Real.sin (2 * π * y) / (4 * δ))) with hφ
  have hcont : Continuous φ := by unfold φ; fun_prop
  have hb : ∀ y, 0 ≤ φ y ∧ φ y ≤ 1 := fun y =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hmid : ∀ y ∈ Set.Icc (1 / 2 + δ) (1 - δ), φ y = 0 := by
    intro y hy
    have := sin_two_pi_ge hδ (t := y - 1 / 2) (by linarith [hy.1]) (by linarith [hy.2])
    have e : Real.sin (2 * π * y) = - Real.sin (2 * π * (y - 1 / 2)) := by
      rw [show 2 * π * (y - 1 / 2) = 2 * π * y - π by ring, Real.sin_sub_pi]; ring
    have h4 : Real.sin (2 * π * y) / (4 * δ) ≤ -1 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    simp only [φ]
    rw [max_eq_left]
    linarith [min_le_right 1 (1 + Real.sin (2 * π * y) / (4 * δ))]
  refine ⟨φ, hcont, ?_, hb, ?_, ?_⟩
  · intro y
    simp only [φ]
    rw [show 2 * π * (y + 1) = 2 * π * y + 2 * π by ring, Real.sin_add_two_pi]
  · intro y hy
    have h0 : 0 ≤ Real.sin (2 * π * y) := by
      rw [show 2 * π * y = 2 * π * Int.fract y + (⌊y⌋ : ℤ) * (2 * π) by
        rw [Int.fract]; ring, Real.sin_add_int_mul_two_pi]
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · have := Int.fract_nonneg y; positivity
      · have := Int.fract_lt_one y; nlinarith
    simp only [φ]
    have : 0 ≤ Real.sin (2 * π * y) / (4 * δ) := by positivity
    rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
  · have hi : ∀ a b, IntervalIntegrable φ MeasureTheory.volume a b := fun a b =>
      hcont.intervalIntegrable a b
    have h1 : ∫ y in (0 : ℝ)..(1 / 2 + δ), φ y ≤ 1 / 2 + δ := by
      have := intervalIntegral.integral_mono_on (a := 0) (b := 1 / 2 + δ) (by linarith)
        (hi _ _) (intervalIntegrable_const (c := (1 : ℝ))) (fun y _ => (hb y).2)
      simpa using this
    have h2 : ∫ y in (1 / 2 + δ)..(1 - δ), φ y = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro y hy
        rw [Set.uIcc_of_le (by linarith)] at hy
        exact hmid y hy
    have h3 : ∫ y in (1 - δ)..1, φ y ≤ δ := by
      have := intervalIntegral.integral_mono_on (a := 1 - δ) (b := 1) (by linarith)
        (hi _ _) (intervalIntegrable_const (c := (1 : ℝ))) (fun y _ => (hb y).2)
      simpa using this
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 / 2 + δ))
      (hi (1 / 2 + δ) 1), ← intervalIntegral.integral_add_adjacent_intervals
      (hi (1 / 2 + δ) (1 - δ)) (hi (1 - δ) 1)]
    linarith
theorem continuous_e : Continuous e := by
  unfold e; fun_prop

theorem continuous_trigPoly (K : ℕ) (c : ℤ → ℂ) : Continuous (trigPoly K c) := by
  unfold trigPoly
  refine continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_e.comp ?_)
  fun_prop

theorem integral_e_int (k : ℤ) : ∫ y in (0 : ℝ)..1, e (k * y) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [e]
  · have h : (2 * π * Complex.I * k : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, hk]
    have := integral_exp_mul_complex (a := 0) (b := 1) h
    simp only [e]
    have h2 : ∀ y : ℝ, Complex.exp (2 * π * Complex.I * ((k : ℝ) * y : ℝ)) =
        Complex.exp ((2 * π * Complex.I * k) * (y : ℂ)) := fun y => by
      push_cast; ring_nf
    simp_rw [h2]
    rw [this]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one, mul_one]
    have : Complex.exp (2 * π * Complex.I * k) = 1 := by
      rw [show (2 * π * Complex.I * k : ℂ) = k * (2 * π * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [this]; simp

theorem integral_trigPoly (K : ℕ) (c : ℤ → ℂ) :
    ∫ y in (0 : ℝ)..1, trigPoly K c y = c 0 := by
  unfold trigPoly
  rw [intervalIntegral.integral_finsetSum]
  · have : ∀ k ∈ Icc (-(K : ℤ)) K, ∫ y in (0 : ℝ)..1, c k * e (k * y) =
        if k = 0 then c 0 else 0 := by
      intro k _
      rw [intervalIntegral.integral_const_mul, integral_e_int]
      split_ifs with h <;> simp [h]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' ]
    simp
  · intro k _
    exact (continuous_const.mul (continuous_e.comp (by fun_prop))).intervalIntegrable _ _

theorem trigPoly_mean {K : ℕ} {c : ℤ → ℂ} (h : ∀ y, (trigPoly K c y).im = 0 ∧ 0 ≤ (trigPoly K c y).re) :
    (c 0).im = 0 ∧ 0 ≤ (c 0).re ∧ (c 0).re = ∫ y in (0 : ℝ)..1, (trigPoly K c y).re := by
  have h1 : ∀ y, trigPoly K c y = (((trigPoly K c y).re : ℝ) : ℂ) := fun y =>
    Complex.ext (by simp) (by simp [(h y).1])
  have h2 : c 0 = ((∫ y in (0 : ℝ)..1, (trigPoly K c y).re : ℝ) : ℂ) := by
    rw [← integral_trigPoly K c, intervalIntegral.integral_ofReal.symm]
    exact intervalIntegral.integral_congr fun y _ => h1 y
  rw [h2]
  refine ⟨by simp, ?_, by simp⟩
  simp only [Complex.ofReal_re]
  exact intervalIntegral.integral_nonneg (by norm_num) fun y _ => (h y).2

theorem conj_e (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

theorem exists_trig_majorant {ε : ℝ} (hε : 0 < ε) : ∃ (K : ℕ) (c : ℤ → ℂ),
    (c 0).re ≤ 1 / 2 + ε ∧ ∀ y : ℝ, (trigPoly K c y).im = 0 ∧ 0 ≤ (trigPoly K c y).re ∧
      (Int.fract y < 1 / 2 → 1 ≤ (trigPoly K c y).re) := by
  have hδ : 0 < min ε 1 / 16 := by positivity
  have hδ' : min ε 1 / 16 ≤ 1 / 4 := by linarith [min_le_right ε 1]
  have hδε : min ε 1 / 16 ≤ ε / 16 := by linarith [min_le_left ε 1]
  obtain ⟨φ, hc, hp, hb, h1, hint⟩ := exists_cutoff hδ hδ'
  obtain ⟨N, a, ha⟩ := approxPeriodic hc hp (η := ε / 4) (by positivity)
  set η := ε / 4 with hη
  let c : ℤ → ℂ := fun k => (a k + (starRingEnd ℂ) (a (-k))) / 2 + if k = 0 then (η : ℂ) else 0
  have key : ∀ y, trigPoly N c y =
      ((∑ k ∈ Icc (-(N : ℤ)) N, a k * e (k * y)).re + η : ℝ) := by
    intro y
    set P := ∑ k ∈ Icc (-(N : ℤ)) N, a k * e (k * y) with hP
    have hconj : (starRingEnd ℂ) P =
        ∑ k ∈ Icc (-(N : ℤ)) N, (starRingEnd ℂ) (a (-k)) * e (k * y) := by
      simp only [hP, map_sum, map_mul, conj_e]
      refine Finset.sum_equiv (Equiv.neg ℤ) (by intro i; simp only [Equiv.neg_apply, mem_Icc]; omega) (fun m _ => ?_)
      simp
    have h0 : (0 : ℤ) ∈ Icc (-(N : ℤ)) N := by simp
    have : trigPoly N c y = (P + (starRingEnd ℂ) P) / 2 + η := by
      simp only [trigPoly, c, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, ← Finset.sum_div,
        div_mul_eq_mul_div]
      rw [Finset.sum_ite_eq' (Icc (-(N : ℤ)) N) 0]
      rw [← hP, ← hconj]; simp [h0, e]
    rw [this]
    push_cast; rw [Complex.re_eq_add_conj P]
  have hg : ∀ y, (trigPoly N c y).im = 0 ∧ 0 ≤ (trigPoly N c y).re ∧
      (Int.fract y < 1 / 2 → 1 ≤ (trigPoly N c y).re) := by
    intro y
    have h2 := (Complex.abs_re_le_norm ((φ y : ℂ) - ∑ k ∈ Icc (-(N : ℤ)) N, a k * e (k * y))).trans (ha y)
    rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h2
    rw [key y]
    simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
    refine ⟨by linarith [(hb y).1, h2.2, h2.1], fun hy => ?_⟩
    linarith [h1 y hy, h2.1, h2.2]
  refine ⟨N, c, ?_, hg⟩
  obtain ⟨_, _, hmean⟩ := trigPoly_mean (fun y => ⟨(hg y).1, (hg y).2.1⟩)
  rw [hmean]
  have hcont := Complex.continuous_re.comp (continuous_trigPoly N c)
  have hφi : IntervalIntegrable φ MeasureTheory.volume 0 1 := hc.intervalIntegrable _ _
  have hle : ∫ y in (0 : ℝ)..1, (trigPoly N c y).re ≤ ∫ y in (0 : ℝ)..1, (φ y + 2 * η) := by
    refine intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _)
      (hφi.add intervalIntegrable_const) fun y _ => ?_
    have h2 := (Complex.abs_re_le_norm ((φ y : ℂ) - ∑ k ∈ Icc (-(N : ℤ)) N, a k * e (k * y))).trans (ha y)
    rw [Complex.sub_re, Complex.ofReal_re, abs_le] at h2
    have : (trigPoly N c y).re = (∑ k ∈ Icc (-(N : ℤ)) N, a k * e (k * y)).re + η := by
      rw [key y]; simp
    linarith [h2.1, h2.2]
  rw [intervalIntegral.integral_add hφi intervalIntegrable_const] at hle
  simp at hle
  linarith

theorem e_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) : e (∑ i ∈ s, f i) = ∏ i ∈ s, e (f i) := by
  unfold e
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]

theorem prod_trigPoly {d : ℕ} (K : ℕ) (c : ℤ → ℂ) (y : Fin d → ℝ) :
    ∏ j, trigPoly K c (y j) = ∑ k ∈ Fintype.piFinset (fun _ : Fin d => Icc (-(K : ℤ)) K),
      (∏ j, c (k j)) * e (∑ j, (k j : ℝ) * y j) := by
  unfold trigPoly
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.prod_mul_distrib, e_sum]

theorem card_box_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Finset (Fin d → ℤ)) (δ : ℝ), 0 < δ ∧ (∀ k ∈ K, k ≠ 0) ∧
      ∀ (B : Finset ℕ) (x : ℕ → Fin d → ℝ),
        (∀ k ∈ K, ‖∑ b ∈ B, e (∑ j, (k j : ℝ) * x b j)‖ ≤ δ * B.card) →
        ((B.filter fun b => ∀ j, Int.fract (x b j) < 1 / 2).card : ℝ) ≤
          ((1 / 2) ^ d + ε) * B.card := by
  obtain ⟨t, ht1, ht0⟩ : ∃ t : ℝ, (1 / 2 + t) ^ d < (1 / 2) ^ d + ε / 2 ∧ 0 < t := by
    have hcont : Continuous fun t : ℝ => (1 / 2 + t) ^ d := by fun_prop
    have h : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (1 / 2 + t) ^ d < (1 / 2) ^ d + ε / 2 ∧ 0 < t := by
      refine Filter.Eventually.and ?_ self_mem_nhdsWithin
      have : Filter.Tendsto (fun t : ℝ => (1 / 2 + t) ^ d) (nhdsWithin 0 (Set.Ioi 0))
          (nhds ((1 / 2) ^ d)) := by
        have := hcont.tendsto 0
        simp only [add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact this.eventually (gt_mem_nhds (by linarith))
    exact h.exists
  obtain ⟨N, c, hc0, hg⟩ := exists_trig_majorant ht0
  obtain ⟨him, hnn, -⟩ := trigPoly_mean (fun y => ⟨(hg y).1, (hg y).2.1⟩)
  set P := Fintype.piFinset (fun _ : Fin d => Icc (-(N : ℤ)) N) with hP
  have h0P : (0 : Fin d → ℤ) ∈ P := by simp [hP, Fintype.mem_piFinset]
  set M := ∑ k ∈ P.erase 0, ‖∏ j, c (k j)‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨P.erase 0, ε / (2 * (M + 1)), by positivity, fun k hk => (Finset.mem_erase.1 hk).1,
    fun B x hS => ?_⟩
  have hc0r : c 0 = ((c 0).re : ℂ) := Complex.ext (by simp) (by simp [him])
  -- real-valued product
  have hG : ∀ b, ∏ j, ((trigPoly N c (x b j)).re : ℂ) = ∏ j, trigPoly N c (x b j) := by
    intro b
    refine Finset.prod_congr rfl fun j _ => Complex.ext (by simp) (by simp [(hg _).1])
  -- indicator bound
  have hcard : ((B.filter fun b => ∀ j, Int.fract (x b j) < 1 / 2).card : ℝ) ≤
      ∑ b ∈ B, ∏ j, (trigPoly N c (x b j)).re := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs with h
    · simp only [Nat.cast_one]
      exact Finset.one_le_prod₀ fun j _ => (hg _).2.2 (h j)
    · simp only [Nat.cast_zero]
      exact Finset.prod_nonneg fun j _ => (hg _).2.1
  have hsum : ((∑ b ∈ B, ∏ j, (trigPoly N c (x b j)).re : ℝ) : ℂ) =
      (c 0) ^ d * B.card + ∑ k ∈ P.erase 0, (∏ j, c (k j)) * ∑ b ∈ B, e (∑ j, (k j : ℝ) * x b j) := by
    push_cast
    simp only [hG, prod_trigPoly]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [← Finset.add_sum_erase P _ h0P]
    congr 1
    simp [e]
  have hpow : (c 0) ^ d * (B.card : ℂ) = (((c 0).re ^ d * B.card : ℝ) : ℂ) := by
    conv_lhs => rw [hc0r]
    push_cast; rfl
  rw [hpow] at hsum
  set T := ∑ k ∈ P.erase 0, (∏ j, c (k j)) * ∑ b ∈ B, e (∑ j, (k j : ℝ) * x b j) with hT
  have hR := congrArg Complex.re hsum
  rw [Complex.ofReal_re, Complex.add_re, Complex.ofReal_re] at hR
  have hTn : T.re ≤ M * (ε / (2 * (M + 1)) * B.card) := by
    refine (Complex.re_le_norm T).trans ?_
    refine (norm_sum_le _ _).trans ?_
    rw [hM, Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hS k hk) (norm_nonneg _)
  have hMd : M * (ε / (2 * (M + 1)) * B.card) ≤ ε / 2 * B.card := by
    have h1 : M * (ε / (2 * (M + 1))) ≤ ε / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc M * (ε / (2 * (M + 1)) * B.card) = (M * (ε / (2 * (M + 1)))) * B.card := by ring
      _ ≤ ε / 2 * B.card := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
  have hpw : (c 0).re ^ d ≤ (1 / 2 + t) ^ d := pow_le_pow_left₀ hnn hc0 d
  have hB : (0 : ℝ) ≤ B.card := Nat.cast_nonneg _
  have : (c 0).re ^ d * B.card ≤ ((1 / 2) ^ d + ε / 2) * B.card :=
    mul_le_mul_of_nonneg_right (hpw.trans ht1.le) hB
  nlinarith

end Proofs.Erdos727

end
