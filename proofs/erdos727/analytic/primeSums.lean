module

public import proofs.erdos727.analytic.primeRecip
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Sumas sobre rangos de primos

Herramientas para la cota de unión de las secciones 8–10 de la nota. Para cada primo `p`
de un rango, los `t ∈ [T, 2T]` con `p ∣ a·t + b` son como mucho `T/p + 1`; estas son las
sumas de esas cotas.

* `tendsto_primeCounting_div`: `π(x) = o(x)` (de `Nat.primeCounting'_add_le` con un
  primorial).
* `sum_primes_Ioc_rpow_le`: `Σ_{T^α < p ≤ T^β} (T/p + 1) ≤ (log(β/α) + ε)·T` para `T`
  grande, si `0 < α < β ≤ 1`.
* `sum_primes_Ioc_linear_le`: `Σ_{T < p ≤ C·T} (T/p + 1) ≤ ε·T` para `T` grande.
* `sum_inv_sq_primes_le`: `Σ_{p > P} T/p² ≤ T/P`, para el caso `p² ∣ m + c` (sección 5).
-/

@[expose] public section

namespace Proofs.Erdos727

open Finset Filter Real Topology

/-- `Σ_{y < p ≤ z} f(p)` sobre primos, con `y, z` reales. -/
noncomputable def sumPrimesIoc (y z : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, f p

theorem tendsto_primeCounting_floor_div :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / x) atTop (𝓝 0) := by
  have h1 := (Asymptotics.isEquivalent_iff_tendsto_one (u := fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ))
    (v := fun x : ℝ => x / Real.log x)
    (by filter_upwards [eventually_gt_atTop 1] with x hx
        exact (div_pos (by linarith) (Real.log_pos hx)).ne')).1 Nat.isEquivalent_primeCounting
  have h2 := h1.mul (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop)
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  have : x ≠ 0 := by positivity
  simp only [Pi.div_apply, Function.comp]
  field_simp

theorem tendsto_primeCounting_div :
    Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / n) atTop (𝓝 0) := by
  have := tendsto_primeCounting_floor_div.comp tendsto_natCast_atTop_atTop
  refine this.congr fun n => ?_
  simp

theorem sumPrimesIoc_le {y z : ℝ} (hyz : ⌊y⌋₊ ≤ ⌊z⌋₊) (T : ℕ) :
    sumPrimesIoc y z (fun p => ((T / p + 1 : ℕ) : ℝ)) ≤
      T * (primeRecipSum z - primeRecipSum y) + Nat.primeCounting ⌊z⌋₊ := by
  have hunion : (Iic ⌊z⌋₊).filter Nat.Prime =
      (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime ∪ (Iic ⌊y⌋₊).filter Nat.Prime := by
    ext n; simp only [mem_union, mem_filter, mem_Ioc, mem_Iic]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : n ≤ ⌊y⌋₊
      · exact Or.inr ⟨h, h2⟩
      · exact Or.inl ⟨⟨by omega, h1⟩, h2⟩
    · rintro (⟨⟨_, h1⟩, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨by omega, h2⟩
  have hdisj : Disjoint ((Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime) ((Iic ⌊y⌋₊).filter Nat.Prime) := by
    refine disjoint_filter_filter ?_
    rw [disjoint_left]
    intro n h1 h2
    simp only [mem_Ioc, mem_Iic] at h1 h2
    omega
  have hrec : primeRecipSum z - primeRecipSum y =
      ∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, (1 : ℝ) / p := by
    unfold primeRecipSum
    rw [hunion, sum_union hdisj]; ring
  have hcard : (((Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime).card : ℝ) ≤ Nat.primeCounting ⌊z⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact_mod_cast Finset.card_le_card (fun p hp => by
      rw [Nat.mem_primesLE]
      simp only [mem_filter, mem_Ioc] at hp
      exact ⟨hp.1.2, hp.2⟩)
  unfold sumPrimesIoc
  calc _ ≤ ∑ p ∈ (Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime, ((T : ℝ) * (1 / p) + 1) := by
        refine sum_le_sum fun p _ => ?_
        have : ((T / p : ℕ) : ℝ) ≤ (T : ℝ) / p := Nat.cast_div_le
        push_cast
        rw [mul_one_div]; linarith
    _ = T * (primeRecipSum z - primeRecipSum y) + (((Ioc ⌊y⌋₊ ⌊z⌋₊).filter Nat.Prime).card : ℝ) := by
        rw [hrec, sum_add_distrib, ← mul_sum]; simp
    _ ≤ _ := by linarith

theorem primeRecipSum_nonneg (x : ℝ) : 0 ≤ primeRecipSum x :=
  Finset.sum_nonneg fun p _ => by positivity

theorem primeRecipSum_mono {x y : ℝ} (_hx : 0 ≤ x) (hxy : x ≤ y) :
    primeRecipSum x ≤ primeRecipSum y := by
  unfold primeRecipSum
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => by positivity
  intro p hp
  simp only [mem_filter, mem_Iic] at hp ⊢
  exact ⟨hp.1.trans (Nat.floor_le_floor hxy), hp.2⟩

theorem sum_primes_Ioc_rpow_le {α β ε : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hβ : β ≤ 1) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop,
      sumPrimesIoc ((T : ℝ) ^ α) ((T : ℝ) ^ β) (fun p => ((T / p + 1 : ℕ) : ℝ)) ≤
        (log (β / α) + ε) * T := by
  have hm := (tendsto_primeRecipSum_rpow' hα hαβ).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 : ∀ᶠ T : ℕ in atTop, primeRecipSum ((T : ℝ) ^ β) - primeRecipSum ((T : ℝ) ^ α) <
      log (β / α) + ε / 2 :=
    hm.eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ T : ℕ in atTop, (Nat.primeCounting T : ℝ) / T < ε / 2 :=
    tendsto_primeCounting_div.eventually (gt_mem_nhds (by linarith))
  filter_upwards [h1, h2, eventually_ge_atTop 1] with T hT1 hT2 hT
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hab : (T : ℝ) ^ α ≤ (T : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hT' hαβ.le
  have hbT : (T : ℝ) ^ β ≤ T := by
    simpa using Real.rpow_le_rpow_of_exponent_le hT' hβ
  have hfl : ⌊(T : ℝ) ^ β⌋₊ ≤ T := by
    exact_mod_cast (Nat.floor_le_floor hbT).trans (by simp)
  have hπ : (Nat.primeCounting ⌊(T : ℝ) ^ β⌋₊ : ℝ) ≤ Nat.primeCounting T := by
    exact_mod_cast Nat.monotone_primeCounting hfl
  have hπ2 : (Nat.primeCounting T : ℝ) ≤ ε / 2 * T := by
    exact ((div_lt_iff₀ hTpos).1 hT2).le
  have := sumPrimesIoc_le (Nat.floor_le_floor hab) T
  nlinarith

theorem sum_primes_Ioc_linear_le {C ε : ℝ} (hC : 1 ≤ C) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop,
      sumPrimesIoc (T : ℝ) (C * T) (fun p => ((T / p + 1 : ℕ) : ℝ)) ≤ ε * T := by
  have hC0 : 0 < C := by linarith
  set γ : ℝ := min 1 (ε / 4) with hγ
  have hγ0 : 0 < γ := lt_min one_pos (by linarith)
  have hγε : γ ≤ ε / 4 := min_le_right _ _
  have hlog : Real.log (1 + γ) ≤ γ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + γ by linarith)
    linarith
  have hlim := (tendsto_primeRecipSum_rpow' (α := 1) (β := 1 + γ) one_pos
    (by linarith)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 : ∀ᶠ T : ℕ in atTop,
      primeRecipSum ((T : ℝ) ^ (1 + γ)) - primeRecipSum ((T : ℝ) ^ (1 : ℝ)) < ε / 2 := by
    refine hlim.eventually (gt_mem_nhds ?_)
    rw [div_one]
    linarith
  have h3 : ∀ᶠ T : ℕ in atTop, C ≤ (T : ℝ) ^ γ :=
    ((tendsto_rpow_atTop hγ0).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop C)
  have hπ := tendsto_primeCounting_floor_div.comp (tendsto_id.const_mul_atTop hC0 |>.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  have h2 : ∀ᶠ T : ℕ in atTop, (Nat.primeCounting ⌊C * T⌋₊ : ℝ) / (C * T) < ε / (2 * C) :=
    hπ.eventually (gt_mem_nhds (by positivity))
  filter_upwards [h1, h2, h3, eventually_ge_atTop 1] with T hT1 hT2 hT3 hT
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hTpos : (0 : ℝ) < T := by linarith
  have hCle : C * T ≤ (T : ℝ) ^ (1 + γ) := by
    rw [Real.rpow_add hTpos, Real.rpow_one]
    nlinarith
  have hmono := primeRecipSum_mono (x := C * T) (y := (T : ℝ) ^ (1 + γ)) (by positivity) hCle
  rw [Real.rpow_one] at hT1
  have hCT : (0 : ℝ) < C * T := by positivity
  have hle : ⌊(T : ℝ)⌋₊ ≤ ⌊C * (T : ℝ)⌋₊ := Nat.floor_le_floor (by nlinarith)
  have hπ2 : (Nat.primeCounting ⌊C * T⌋₊ : ℝ) ≤ ε / 2 * T := by
    have := ((div_lt_iff₀ hCT).1 hT2).le
    calc _ ≤ ε / (2 * C) * (C * T) := this
      _ = _ := by field_simp
  have := sumPrimesIoc_le hle T
  nlinarith

theorem sum_inv_sq_primes_le (P z : ℕ) (hP : 1 ≤ P) (T : ℕ) :
    ∑ p ∈ (Ioc P z).filter Nat.Prime, ((T / p ^ 2 : ℕ) : ℝ) ≤ T / P := by
  have key : ∀ z : ℕ, P ≤ z → ∑ n ∈ Ioc P z, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / P - 1 / z := by
    intro z hz
    induction z, hz using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ioc_succ_top (by omega)]
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / k - 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast
        have hk1 : (0 : ℝ) < k + 1 := by linarith
        rw [div_sub_div _ _ hk0.ne' hk1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
  have hsum : ∑ n ∈ Ioc P z, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / P := by
    by_cases hz : P ≤ z
    · have := key z hz
      have : (0 : ℝ) ≤ 1 / z := by positivity
      linarith
    · rw [Finset.Ioc_eq_empty (by omega)]
      simp
  calc _ ≤ ∑ p ∈ (Ioc P z).filter Nat.Prime, (T : ℝ) * (1 / (p : ℝ) ^ 2) := by
        refine sum_le_sum fun p _ => ?_
        have : ((T / p ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) / ((p ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
        push_cast at this
        rw [mul_one_div]; exact this
    _ ≤ ∑ n ∈ Ioc P z, (T : ℝ) * (1 / (n : ℝ) ^ 2) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = T * ∑ n ∈ Ioc P z, (1 : ℝ) / (n : ℝ) ^ 2 := by rw [mul_sum]
    _ ≤ T * (1 / P) := by gcongr
    _ = _ := by rw [mul_one_div]

end Proofs.Erdos727

end
