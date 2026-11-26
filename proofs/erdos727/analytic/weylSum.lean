module

public import proofs.erdos727.analytic.vanDerCorput
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sumas de Weyl cuadráticas

Cota para `S = Σ_{N ≤ b < N+L} e(α·b² + β·b)` con `λ = 2|α| ≤ 1/4`:

`‖S‖ ≤ 6·(L·√(λ·(1 + log(1/λ))) + √((1 + log(1/λ))/λ))`.

Es el test de la segunda derivada de van der Corput (ecuación (16) de la nota) con una
pérdida de `√log`, que no afecta al lema 3. Esquema:

1. `norm_sum_e_linear_le`: suma geométrica, `‖Σ e(θ·b)‖ ≤ 1/(2|θ|)` si `0 < |θ| ≤ 1/2`.
2. `norm_sq_sum_le`: diferenciación de Weyl,
   `‖Σ u_b‖² ≤ M + 2·Σ_{1 ≤ h < M} ‖Σ_b u_{b+h}·conj(u_b)‖` si `‖u_b‖ = 1`.
3. `norm_sq_sum_e_quadratic_le_of_short`: en bloques de longitud `M ≤ 1/(2λ)`,
   `‖S_M‖² ≤ M + (1 + log M)/λ`.
4. `norm_sum_e_quadratic_le`: se parte `[N, N+L)` en bloques de longitud `⌊1/(2λ)⌋`.
-/

@[expose] public section

namespace Proofs.Erdos727

open Finset Real

theorem e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem e_neg (x : ℝ) : e (-x) = (starRingEnd ℂ) (e x) := by
  unfold e
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

private theorem e_nat_mul (θ : ℝ) (n : ℕ) : e (θ * n) = (e θ) ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem four_mul_abs_le_norm_e_sub_one (θ : ℝ) (h1 : |θ| ≤ 1 / 2) :
    4 * |θ| ≤ ‖e θ - 1‖ := by
  have h : e θ = Complex.exp (Complex.I * ((2 * π * θ : ℝ) : ℂ)) := by
    unfold e
    congr 1
    push_cast
    ring
  rw [h, Complex.norm_exp_I_mul_ofReal_sub_one]
  have hs : 2 * |θ| ≤ |Real.sin (π * θ)| := by
    have hpi := Real.pi_pos
    have hx : |π * θ| ≤ π / 2 := by
      rw [abs_mul, abs_of_pos hpi]; nlinarith
    have := Real.mul_abs_le_abs_sin hx
    rw [abs_mul, abs_of_pos hpi] at this
    have e1 : 2 / π * (π * |θ|) = 2 * |θ| := by field_simp
    rwa [e1] at this
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  have : (2 * π * θ) / 2 = π * θ := by ring
  rw [this]
  norm_num
  linarith

theorem norm_sum_e_linear_le (θ : ℝ) (N M : ℕ) (h0 : θ ≠ 0) (h1 : |θ| ≤ 1 / 2) :
    ‖∑ b ∈ Ico N (N + M), e (θ * b)‖ ≤ 1 / (2 * |θ|) := by
  have hk := four_mul_abs_le_norm_e_sub_one θ h1
  have hpos : 0 < |θ| := abs_pos.mpr h0
  have hne : e θ - 1 ≠ 0 := by
    intro h
    rw [h, norm_zero] at hk
    linarith
  have hsum : ∑ b ∈ Ico N (N + M), e (θ * b) = (e θ) ^ N * (((e θ) ^ M - 1) / (e θ - 1)) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    have : ∀ k ∈ range M, e (θ * ((N + k : ℕ) : ℝ)) = (e θ) ^ N * (e θ) ^ k := by
      intro k _
      rw [e_nat_mul, pow_add]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    rw [geom_sum_eq (fun h => hne (by rw [h]; ring)) M]
  rw [hsum, norm_mul, norm_pow, norm_e, one_pow, one_mul, norm_div]
  have hnum : ‖(e θ) ^ M - 1‖ ≤ 2 := by
    calc ‖(e θ) ^ M - 1‖ ≤ ‖(e θ) ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_e]; norm_num
  rw [div_le_div_iff₀ (by linarith) (by positivity)]
  nlinarith

private theorem sumRangeRangeReindex (g : ℕ → ℕ → ℝ) (M : ℕ) :
    ∑ i ∈ range M, ∑ j ∈ range i, g i j =
      ∑ h ∈ Ico 1 M, ∑ k ∈ range (M - h), g (k + h) k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.1 - x.2, x.2⟩) (fun x _ => ⟨x.2 + x.1, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx ⊢
    omega
  · rintro ⟨h, k⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hx ⊢
    omega
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    omega
  · rintro ⟨h, k⟩ hx
    simp
  · rintro ⟨i, j⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx
    have : j + (i - j) = i := by omega
    simp [this]

private theorem sumRangeSqSymm (a : ℕ → ℕ → ℝ) (hd : ∀ i, a i i = 1) (hs : ∀ i j, a i j = a j i)
    (M : ℕ) :
    ∑ i ∈ range M, ∑ j ∈ range M, a i j = M + 2 * ∑ i ∈ range M, ∑ j ∈ range i, a i j := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => ∑ j ∈ range i, a i j)]
    simp only [Finset.sum_range_succ, hd]
    have : ∑ x ∈ range m, a x m = ∑ j ∈ range m, a m j :=
      Finset.sum_congr rfl fun x _ => hs _ _
    rw [Finset.sum_add_distrib, this, ih]
    push_cast
    ring

theorem norm_sq_sum_le (u : ℕ → ℂ) (hu : ∀ b, ‖u b‖ = 1) (N M : ℕ) :
    ‖∑ b ∈ Ico N (N + M), u b‖ ^ 2 ≤
      M + 2 * ∑ h ∈ Ico 1 M, ‖∑ b ∈ Ico N (N + M - h), u (b + h) * (starRingEnd ℂ) (u b)‖ := by
  set v : ℕ → ℂ := fun k => u (N + k) with hv
  have hS : ∑ b ∈ Ico N (N + M), u b = ∑ k ∈ range M, v k := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hT : ∀ h ∈ Ico 1 M, ∑ b ∈ Ico N (N + M - h), u (b + h) * (starRingEnd ℂ) (u b) =
      ∑ k ∈ range (M - h), v (k + h) * (starRingEnd ℂ) (v k) := by
    intro h hh
    rw [Finset.mem_Ico] at hh
    rw [Nat.add_sub_assoc hh.2.le, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hv, add_assoc]
  have hR : ∑ h ∈ Ico 1 M, ‖∑ b ∈ Ico N (N + M - h), u (b + h) * (starRingEnd ℂ) (u b)‖ =
      ∑ h ∈ Ico 1 M, ‖∑ k ∈ range (M - h), v (k + h) * (starRingEnd ℂ) (v k)‖ :=
    Finset.sum_congr rfl fun h hh => by rw [hT h hh]
  rw [hS, hR]
  have hnorm : ‖∑ k ∈ range M, v k‖ ^ 2 =
      ∑ i ∈ range M, ∑ j ∈ range M, (v i * (starRingEnd ℂ) (v j)).re := by
    have h : (∑ k ∈ range M, v k) * (starRingEnd ℂ) (∑ k ∈ range M, v k) =
        ((‖∑ k ∈ range M, v k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 := congrArg Complex.re h
    rw [Complex.ofReal_re, map_sum, Finset.sum_mul_sum, Complex.re_sum] at h2
    rw [← h2]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.re_sum]
  rw [hnorm, sumRangeSqSymm (fun i j => (v i * (starRingEnd ℂ) (v j)).re),
    sumRangeRangeReindex (fun i j => (v i * (starRingEnd ℂ) (v j)).re)]
  · gcongr
    rw [← Complex.re_sum]
    exact Complex.re_le_norm _
  · intro i
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [hv, hu]
  · intro i j
    rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]

theorem norm_sq_sum_e_quadratic_le_of_short (α β : ℝ) (N M : ℕ) (hα : α ≠ 0)
    (hM : (M : ℝ) ≤ 1 / (2 * (2 * |α|))) :
    ‖∑ b ∈ Ico N (N + M), e (α * b ^ 2 + β * b)‖ ^ 2 ≤
      M + (1 + log M) / (2 * |α|) := by
  have hα0 : 0 < |α| := abs_pos.mpr hα
  set u : ℕ → ℂ := fun b => e (α * b ^ 2 + β * b) with hu_def
  have W := norm_sq_sum_le u (fun b => norm_e _) N M
  have hT : ∀ h ∈ Ico 1 M,
      ‖∑ b ∈ Ico N (N + M - h), u (b + h) * (starRingEnd ℂ) (u b)‖ ≤
        (1 / (2 * (2 * |α|))) * (1 / (h : ℝ)) := by
    intro h hh
    rw [Finset.mem_Ico] at hh
    have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh.1
    have hhM : (h : ℝ) ≤ M := by exact_mod_cast hh.2.le
    have hpt : ∀ b : ℕ, u (b + h) * (starRingEnd ℂ) (u b) =
        e (α * h ^ 2 + β * h) * e (2 * α * h * b) := by
      intro b
      simp only [hu_def]
      rw [← e_neg, ← e_add, ← e_add]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl fun b _ => hpt b, ← Finset.mul_sum, norm_mul, norm_e, one_mul]
    have hθ0 : 2 * α * h ≠ 0 := by positivity
    have habs : |2 * α * h| = 2 * |α| * h := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), Nat.abs_cast]
    have hθ1 : |2 * α * h| ≤ 1 / 2 := by
      rw [habs]
      have hM' := hM
      rw [le_div_iff₀ (by positivity)] at hM'
      nlinarith [abs_nonneg α]
    have hN : N + M - h = N + (M - h) := by omega
    rw [hN]
    refine (norm_sum_e_linear_le (2 * α * h) N (M - h) hθ0 hθ1).trans (le_of_eq ?_)
    rw [habs]
    field_simp
  have hharm : ∑ h ∈ Ico 1 M, (1 / (h : ℝ)) ≤ 1 + log M := by
    refine le_trans ?_ (harmonic_le_one_add_log M)
    rw [harmonic_eq_sum_Icc]
    push_cast
    refine le_of_eq_of_le ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Icc_self) fun i _ _ => by positivity)
    exact Finset.sum_congr rfl fun i _ => by simp
  calc ‖∑ b ∈ Ico N (N + M), u b‖ ^ 2
      ≤ M + 2 * ∑ h ∈ Ico 1 M, ‖∑ b ∈ Ico N (N + M - h),
          u (b + h) * (starRingEnd ℂ) (u b)‖ := W
    _ ≤ M + 2 * ∑ h ∈ Ico 1 M, (1 / (2 * (2 * |α|))) * (1 / (h : ℝ)) := by
        gcongr with h hh
        exact hT h hh
    _ = M + (1 / (2 * |α|)) * ∑ h ∈ Ico 1 M, (1 / (h : ℝ)) := by
        rw [← Finset.mul_sum]
        field_simp
    _ ≤ M + (1 / (2 * |α|)) * (1 + log M) := by
        gcongr
    _ = M + (1 + log M) / (2 * |α|) := by ring

theorem norm_sum_e_quadratic_le (α β : ℝ) (N L : ℕ) (hα : α ≠ 0) (hα' : 2 * |α| ≤ 1 / 4) :
    ‖∑ b ∈ Ico N (N + L), e (α * b ^ 2 + β * b)‖ ≤
      6 * (L * √(2 * |α| * (1 + log (1 / (2 * |α|)))) +
        √((1 + log (1 / (2 * |α|))) / (2 * |α|))) := by
  have hα0 : 0 < |α| := abs_pos.mpr hα
  set u : ℕ → ℂ := fun b => e (α * b ^ 2 + β * b) with hu_def
  have hshort := norm_sq_sum_e_quadratic_le_of_short α β
  set l : ℝ := 2 * |α| with hl
  have hl0 : 0 < l := by positivity
  have hl4 : l ≤ 1 / 4 := hα'
  have hx2 : 2 ≤ 1 / (2 * l) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hℓ : 0 ≤ log (1 / l) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hl0]; linarith
  set ℓ : ℝ := log (1 / l) with hℓdef
  set H : ℕ := ⌊1 / (2 * l)⌋₊ with hHdef
  have hH1 : (H : ℝ) ≤ 1 / (2 * l) := Nat.floor_le (by positivity)
  have hH2 : 1 / (2 * l) < H + 1 := Nat.lt_floor_add_one _
  have hH3 : 1 / (4 * l) ≤ H := by
    have : 1 / (4 * l) = (1 / (2 * l)) / 2 := by field_simp; ring
    rw [this]; linarith
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le (by positivity) hH3
  have hHnat : 0 < H := by exact_mod_cast hHpos
  set B : ℝ := √(2 * (1 + ℓ) / l) with hB
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  have hblock : ∀ a n : ℕ, n ≤ H → ‖∑ b ∈ Ico a (a + n), u b‖ ≤ B := by
    intro a n hn
    have hnR : (n : ℝ) ≤ 1 / (2 * l) := le_trans (by exact_mod_cast hn) hH1
    have h1 := hshort a n hα hnR
    have hlog : log n ≤ ℓ := by
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · rw [h0]; simpa using hℓ
      · apply Real.log_le_log (by exact_mod_cast hpos)
        refine hnR.trans ?_
        apply one_div_le_one_div_of_le hl0
        linarith
    have h2 : (n : ℝ) + (1 + log n) / l ≤ 2 * (1 + ℓ) / l := by
      have h3 : (n : ℝ) ≤ (1 + ℓ) / l := by
        refine hnR.trans ?_
        rw [div_le_div_iff₀ (by positivity) hl0]
        nlinarith
      have h4 : (1 + log n) / l ≤ (1 + ℓ) / l :=
        div_le_div_of_nonneg_right (by linarith) hl0.le
      have : 2 * (1 + ℓ) / l = (1 + ℓ) / l + (1 + ℓ) / l := by ring
      linarith
    calc ‖∑ b ∈ Ico a (a + n), u b‖ = √(‖∑ b ∈ Ico a (a + n), u b‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ B := Real.sqrt_le_sqrt (h1.trans h2)
  have hblocks : ∀ q a : ℕ, ‖∑ b ∈ Ico a (a + q * H), u b‖ ≤ q * B := by
    intro q
    induction q with
    | zero => intro a; simp
    | succ q ih =>
      intro a
      have hsplit := Finset.sum_Ico_consecutive u (Nat.le_add_right a (q * H))
        (show a + q * H ≤ a + (q + 1) * H by nlinarith)
      rw [← hsplit]
      refine (norm_add_le _ _).trans ?_
      have h1 := ih a
      have h2 := hblock (a + q * H) H le_rfl
      have : a + (q + 1) * H = a + q * H + H := by ring
      rw [this]
      push_cast
      linarith
  have hsplitL : ‖∑ b ∈ Ico N (N + L), u b‖ ≤ ((L / H : ℕ) + 1) * B := by
    have hL : L = (L / H) * H + L % H := by
      rw [mul_comm]; exact (Nat.div_add_mod L H).symm
    have hr : L % H < H := Nat.mod_lt _ hHnat
    have hsplit := Finset.sum_Ico_consecutive u (Nat.le_add_right N ((L / H) * H))
      (show N + (L / H) * H ≤ N + L by omega)
    rw [← hsplit]
    refine (norm_add_le _ _).trans ?_
    have h1 := hblocks (L / H) N
    have h2 := hblock (N + (L / H) * H) (L % H) hr.le
    have : N + L = N + (L / H) * H + L % H := by omega
    rw [this]
    linarith
  have hq : ((L / H : ℕ) : ℝ) ≤ 4 * l * L := by
    have h1 : ((L / H : ℕ) : ℝ) * H ≤ L := by exact_mod_cast Nat.div_mul_le_self L H
    have h2 : ((L / H : ℕ) : ℝ) * (1 / (4 * l)) ≤ L :=
      le_trans (mul_le_mul_of_nonneg_left hH3 (Nat.cast_nonneg _)) h1
    have h3 : ((L / H : ℕ) : ℝ) * (1 / (4 * l)) = ((L / H : ℕ) : ℝ) / (4 * l) := by ring
    rw [h3, div_le_iff₀ (by positivity)] at h2
    linarith
  set t : ℝ := √((1 + ℓ) / l) with ht
  set s : ℝ := √(l * (1 + ℓ)) with hs
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hlt : l * t = s := by
    rw [hs, show l * (1 + ℓ) = l ^ 2 * ((1 + ℓ) / l) by field_simp, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hl0.le]
  have hBt : B = √2 * t := by
    rw [hB, ht, ← Real.sqrt_mul (by norm_num)]
    congr 1
    ring
  have h2 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ ((L / H : ℕ) : ℝ) := Nat.cast_nonneg _
  refine hsplitL.trans ?_
  rw [hBt]
  have h5 : (((L / H : ℕ) : ℝ) + 1) * (√2 * t) ≤ (4 * l * L + 1) * (3 / 2 * t) := by
    apply mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h2 ht0) (by positivity)
    positivity
  have h6 : (4 * l * L + 1) * (3 / 2 * t) = 6 * (L * (l * t)) + 3 / 2 * t := by ring
  rw [hlt] at h6
  nlinarith

end Proofs.Erdos727

end
