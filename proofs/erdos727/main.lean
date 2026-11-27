module

public import proofs.erdos727.density
public import proofs.erdos727.fixedPrimes
public import proofs.erdos727.smallPrimes
public import proofs.erdos727.largePrimes
public import proofs.erdos727.bands

/-!
# Sección 10 de la nota: ensamblaje

Si `t` es malo, hay un primo `p ∣ (n+1)(n+2)` con `v_p(C(2n, n)) < 2·v_p((n+1)(n+2))`.
Según `p`:

1. `p ≤ P`: lema 1 (`fixed_prime_bad_density`), un `o(T)` por primo.
2. `p > P` y `p² ∣ (n+1)(n+2)`: `card_sq_dvd_le`, coste `4/P`.
3. `p > P` y `v_p = 1`, así que `v_p(C) < 2`:
   * `p ≤ T^δ`: lema 2 (`small_primes_bad`), coste `ε(δ)`;
   * `T^δ < p ≤ T^(1/2+η)`: bandas `J = 4, …, J_max` (`card_bad_band_le`) y sus bordes
     (`card_divisible_range_le`), coste `≤ 4·Σ_J 2^(1−J)·log((J+1)/J) + O(η)`;
   * `p > T^(1/2+η)`: solo puede fallar el factor `6t + 5` (`large_primes_good_shift`),
     con coste `½·log((2/3−η)/(1/2+η)) + log(1/(2/3−η)) → ½·log 3`
     (`card_bad_middle_le`, `card_bad_top_le`).

Total: `1 − ρ + ε`, así que hay al menos `(ρ − ε)·T` valores buenos en `[T, 2T]`.
El orden de elección es el de la nota: `P`, luego `δ`, luego `J_max`, luego `η`.
-/

@[expose] public section

namespace Proofs.Erdos727

open Finset Filter Real

/-! ### Conjuntos de `t` malos, por tipo de primo -/

open Classical in
private noncomputable def sFix (T p : ℕ) : Finset ℕ := (Icc T (2 * T)).filter fun t =>
  ((2 * F t).choose (F t)).factorization p < 2 * ((F t + 1) * (F t + 2)).factorization p

open Classical in
private noncomputable def sSq (T P : ℕ) : Finset ℕ := (Icc T (2 * T)).filter fun t =>
  ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ (F t + 1) * (F t + 2)

open Classical in
private noncomputable def sSmall (T : ℕ) (δ : ℝ) : Finset ℕ := (Icc T (2 * T)).filter fun t =>
  ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ (p : ℝ) ≤ (T : ℝ) ^ δ ∧ p ∣ (F t + 1) * (F t + 2) ∧
    ((2 * F t).choose (F t)).factorization p < 2

open Classical in
private noncomputable def sBand (T J : ℕ) (η : ℝ) : Finset ℕ := (Icc T (2 * T)).filter fun t =>
  ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ (T : ℝ) ^ (2 / (J + 1 : ℝ) + η) < p ∧
    (p : ℝ) ≤ (T : ℝ) ^ (2 / (J : ℝ) - η) ∧ p ∣ (F t + 1) * (F t + 2) ∧
    ((2 * F t).choose (F t)).factorization p < 2

open Classical in
private noncomputable def sBorder (T J : ℕ) (η : ℝ) : Finset ℕ := (Icc T (2 * T)).filter fun t =>
  ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ (T : ℝ) ^ (2 / (J : ℝ) - η) < p ∧
    (p : ℝ) ≤ (T : ℝ) ^ (2 / (J : ℝ) + η) ∧ p ∣ (F t + 1) * (F t + 2)

open Classical in
private noncomputable def sMid (T : ℕ) (η : ℝ) : Finset ℕ := (Icc T (2 * T)).filter fun t =>
  ∃ p : ℕ, p.Prime ∧ (T : ℝ) ^ (1 / 2 + η) < p ∧ (p : ℝ) ≤ (T : ℝ) ^ (2 / 3 - η) ∧
    p ∣ 6 * t + 5 ∧ ((2 * F t).choose (F t)).factorization p < 2

open Classical in
private noncomputable def sTop (T : ℕ) (η : ℝ) : Finset ℕ := (Icc T (2 * T)).filter fun t =>
  ∃ p : ℕ, p.Prime ∧ (T : ℝ) ^ (2 / 3 - η) < p ∧ p ∣ 6 * t + 5

/-! ### Cobertura de exponentes -/

private lemma coverExp (η x : ℝ) : ∀ n : ℕ, 2 / ((n : ℝ) + 5) + η < x → x ≤ 1 / 2 + η →
    ∃ j : ℕ, j ≤ n ∧
      ((2 / (((j + 4 : ℕ) : ℝ) + 1) + η < x ∧ x ≤ 2 / ((j + 4 : ℕ) : ℝ) - η) ∨
       (2 / ((j + 4 : ℕ) : ℝ) - η < x ∧ x ≤ 2 / ((j + 4 : ℕ) : ℝ) + η)) := by
  intro n
  induction n with
  | zero =>
    intro h1 h2
    refine ⟨0, le_rfl, ?_⟩
    norm_num at h1 ⊢
    by_cases h : x ≤ 1 / 2 - η
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨lt_of_not_ge h, h2⟩
  | succ n ih =>
    intro h1 h2
    by_cases h : 2 / ((n : ℝ) + 5) + η < x
    · obtain ⟨j, hj, hj2⟩ := ih h h2
      exact ⟨j, by omega, hj2⟩
    · push Not at h
      refine ⟨n + 1, le_rfl, ?_⟩
      have e1 : (((n + 1 + 4 : ℕ) : ℝ)) = (n : ℝ) + 5 := by push_cast; ring
      have e2 : (((n + 1 : ℕ) : ℝ)) = (n : ℝ) + 1 := by push_cast; ring
      rw [e1]
      rw [e2] at h1
      have e3 : (n : ℝ) + 1 + 5 = (n : ℝ) + 5 + 1 := by ring
      rw [e3] at h1
      by_cases h' : x ≤ 2 / ((n : ℝ) + 5) - η
      · exact Or.inl ⟨h1, h'⟩
      · exact Or.inr ⟨lt_of_not_ge h', h⟩

/-! ### Inclusión del conjunto malo en la unión -/

open Classical in
private lemma badSubset {T P n : ℕ} {δ η : ℝ} (hT : 2 ≤ T) (hP : 7 ≤ P)
    (hlow : 2 / ((n : ℝ) + 5) + η ≤ δ)
    (hshift : ∀ t ∈ Icc T (2 * T), ∀ p : ℕ, p.Prime → (T : ℝ) ^ (1 / 2 + η) < p →
      (p ∣ 2 * t + 1 ∨ p ∣ 3 * t + 4 ∨ p ∣ t + 1) → p ^ 2 ∣ (2 * F t).choose (F t)) :
    ((Icc T (2 * T)).filter fun t => ¬ Good (F t)) ⊆
      ((range (P + 1)).filter Nat.Prime).biUnion (sFix T) ∪ sSq T P ∪ sSmall T δ ∪
        (range (n + 1)).biUnion (fun j => sBand T (j + 4) η) ∪
        (range (n + 1)).biUnion (fun j => sBorder T (j + 4) η) ∪ sMid T η ∪ sTop T η := by
  have hT1 : (1 : ℝ) < T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  intro t ht
  simp only [mem_filter] at ht
  obtain ⟨htI, htG⟩ := ht
  rw [good_iff_factorization] at htG
  push Not at htG
  obtain ⟨p, hp⟩ := htG
  have hD0 : (F t + 1) * (F t + 2) ≠ 0 := by positivity
  have hC0 : (2 * F t).choose (F t) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hvp : 0 < ((F t + 1) * (F t + 2)).factorization p := by
    by_contra h
    have : ((F t + 1) * (F t + 2)).factorization p = 0 := by omega
    omega
  have hpp : p.Prime := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_prime _ h] at hvp
    exact lt_irrefl _ hvp
  have hpD : p ∣ (F t + 1) * (F t + 2) := Nat.dvd_of_factorization_pos hvp.ne'
  simp only [mem_union]
  by_cases hpP : p ≤ P
  · have hm : t ∈ ((range (P + 1)).filter Nat.Prime).biUnion (sFix T) :=
      mem_biUnion.2 ⟨p, mem_filter.2 ⟨mem_range.2 (by omega), hpp⟩, mem_filter.2 ⟨htI, hp⟩⟩
    tauto
  push Not at hpP
  by_cases hsq : p ^ 2 ∣ (F t + 1) * (F t + 2)
  · have hm : t ∈ sSq T P := mem_filter.2 ⟨htI, p, hpp, hpP, hsq⟩
    tauto
  have hv1 : ((F t + 1) * (F t + 2)).factorization p < 2 := by
    by_contra h
    exact hsq ((hpp.pow_dvd_iff_le_factorization hD0).2 (by omega))
  have hvC : ((2 * F t).choose (F t)).factorization p < 2 := by omega
  have h7 : 7 ≤ p := by omega
  by_cases hsm : (p : ℝ) ≤ (T : ℝ) ^ δ
  · have hm : t ∈ sSmall T δ := mem_filter.2 ⟨htI, p, hpp, h7, hsm, hpD, hvC⟩
    tauto
  push Not at hsm
  by_cases hlarge : (T : ℝ) ^ (1 / 2 + η) < p
  · have hdvd : p ∣ (2 * t + 1) * (3 * t + 4) * ((t + 1) * (6 * t + 5)) := by
      rw [← family_succ, ← family_add_two]; exact hpD
    have hdvd' : p ∣ 2 * t + 1 ∨ p ∣ 3 * t + 4 ∨ p ∣ t + 1 ∨ p ∣ 6 * t + 5 := by
      rcases hpp.dvd_mul.1 hdvd with h | h
      · rcases hpp.dvd_mul.1 h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases hpp.dvd_mul.1 h with h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
    by_cases h6 : p ∣ 6 * t + 5
    · by_cases hle : (p : ℝ) ≤ (T : ℝ) ^ (2 / 3 - η)
      · have hm : t ∈ sMid T η := mem_filter.2 ⟨htI, p, hpp, hlarge, hle, h6, hvC⟩
        tauto
      · have hm : t ∈ sTop T η := mem_filter.2 ⟨htI, p, hpp, lt_of_not_ge hle, h6⟩
        tauto
    · exfalso
      have h3 : p ∣ 2 * t + 1 ∨ p ∣ 3 * t + 4 ∨ p ∣ t + 1 := by tauto
      have := (hpp.pow_dvd_iff_le_factorization hC0).1 (hshift t htI p hpp hlarge h3)
      omega
  · push Not at hlarge
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    set x := Real.logb T p with hx
    have hpx : (T : ℝ) ^ x = p := Real.rpow_logb hT0 hT1.ne' hp0
    have hδx : δ < x := by
      have : (T : ℝ) ^ δ < (T : ℝ) ^ x := by rw [hpx]; exact hsm
      exact (Real.rpow_lt_rpow_left_iff hT1).1 this
    have hx2 : x ≤ 1 / 2 + η := by
      have : (T : ℝ) ^ x ≤ (T : ℝ) ^ (1 / 2 + η) := by rw [hpx]; exact hlarge
      exact (Real.rpow_le_rpow_left_iff hT1).1 this
    obtain ⟨j, hj, hj2⟩ := coverExp η x n (by linarith) hx2
    have hjm : j ∈ range (n + 1) := mem_range.2 (by omega)
    rcases hj2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h1 : (T : ℝ) ^ (2 / (((j + 4 : ℕ) : ℝ) + 1) + η) < p := by
        rw [← hpx]; exact (Real.rpow_lt_rpow_left_iff hT1).2 ha
      have h2 : (p : ℝ) ≤ (T : ℝ) ^ (2 / ((j + 4 : ℕ) : ℝ) - η) := by
        rw [← hpx]; exact (Real.rpow_le_rpow_left_iff hT1).2 hb
      have hm : t ∈ (range (n + 1)).biUnion (fun j => sBand T (j + 4) η) :=
        mem_biUnion.2 ⟨j, hjm, mem_filter.2 ⟨htI, p, hpp, h7, h1, h2, hpD, hvC⟩⟩
      tauto
    · have h1 : (T : ℝ) ^ (2 / ((j + 4 : ℕ) : ℝ) - η) < p := by
        rw [← hpx]; exact (Real.rpow_lt_rpow_left_iff hT1).2 ha
      have h2 : (p : ℝ) ≤ (T : ℝ) ^ (2 / ((j + 4 : ℕ) : ℝ) + η) := by
        rw [← hpx]; exact (Real.rpow_le_rpow_left_iff hT1).2 hb
      have hm : t ∈ (range (n + 1)).biUnion (fun j => sBorder T (j + 4) η) :=
        mem_biUnion.2 ⟨j, hjm, mem_filter.2 ⟨htI, p, hpp, h7, h1, h2, hpD⟩⟩
      tauto

open Classical in
private lemma badCardLe {T P n : ℕ} {δ η : ℝ} (hT : 2 ≤ T) (hP : 7 ≤ P)
    (hlow : 2 / ((n : ℝ) + 5) + η ≤ δ)
    (hshift : ∀ t ∈ Icc T (2 * T), ∀ p : ℕ, p.Prime → (T : ℝ) ^ (1 / 2 + η) < p →
      (p ∣ 2 * t + 1 ∨ p ∣ 3 * t + 4 ∨ p ∣ t + 1) → p ^ 2 ∣ (2 * F t).choose (F t)) :
    ((Icc T (2 * T)).filter fun t => ¬ Good (F t)).card ≤
      (∑ p ∈ (range (P + 1)).filter Nat.Prime, (sFix T p).card) + (sSq T P).card +
        (sSmall T δ).card + (∑ j ∈ range (n + 1), (sBand T (j + 4) η).card) +
        (∑ j ∈ range (n + 1), (sBorder T (j + 4) η).card) + (sMid T η).card + (sTop T η).card := by
  refine (card_le_card (badSubset hT hP hlow hshift)).trans ?_
  refine (card_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (card_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (card_union_le _ _).trans (add_le_add ?_ card_biUnion_le)
  refine (card_union_le _ _).trans (add_le_add ?_ card_biUnion_le)
  refine (card_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (card_union_le _ _).trans (add_le_add ?_ le_rfl)
  exact card_biUnion_le

/-! ### Aritmética de constantes -/

private lemma bandTermLe (j : ℕ) {η : ℝ} (hη : 0 < η)
    (hηJ : 2 / (((j + 4 : ℕ) : ℝ) + 1) + η < 2 / ((j + 4 : ℕ) : ℝ) - η) :
    4 * (1 / 2 : ℝ) ^ (j + 4 - 1) *
      log ((2 / ((j + 4 : ℕ) : ℝ) - η) / (2 / (((j + 4 : ℕ) : ℝ) + 1) + η)) ≤ 4 * rhoTerm j := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hden : 0 < 2 / (((j + 4 : ℕ) : ℝ) + 1) + η := by positivity
  have hnum : 0 < 2 / ((j + 4 : ℕ) : ℝ) - η := lt_trans hden hηJ
  have hle : (2 / ((j + 4 : ℕ) : ℝ) - η) / (2 / (((j + 4 : ℕ) : ℝ) + 1) + η) ≤
      ((j : ℝ) + 5) / ((j : ℝ) + 4) := by
    have : (2 / ((j + 4 : ℕ) : ℝ)) / (2 / (((j + 4 : ℕ) : ℝ) + 1)) =
        ((j : ℝ) + 5) / ((j : ℝ) + 4) := by
      push_cast; field_simp; ring
    rw [← this]
    refine div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
  have hlog := Real.log_le_log (div_pos hnum hden) hle
  have e : j + 4 - 1 = j + 3 := by omega
  rw [e]
  unfold rhoTerm
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (j + 3) := by positivity
  nlinarith

private lemma borderTermLe {x m η : ℝ} (hx : 4 ≤ x) (hxm : x ≤ m) (hη : 0 < η) (hηm : η ≤ 1 / m) :
    log ((2 / x + η) / (2 / x - η)) ≤ 2 * η * m := by
  have hm : 0 < m := by linarith
  have hx0 : 0 < x := by linarith
  have h1 : 1 / m ≤ 2 / x - η := by
    have : 2 / m ≤ 2 / x := div_le_div_of_nonneg_left (by norm_num) hx0 hxm
    have h2 : 2 / m = 2 * (1 / m) := by ring
    linarith
  have hden : 0 < 2 / x - η := lt_of_lt_of_le (by positivity) h1
  have h2 := Real.log_le_sub_one_of_pos (div_pos (by positivity : 0 < 2 / x + η) hden)
  have h3 : (2 / x + η) / (2 / x - η) - 1 = 2 * η / (2 / x - η) := by
    rw [div_sub_one hden.ne']; congr 1; ring
  rw [h3] at h2
  have h4 : 2 * η / (2 / x - η) ≤ 2 * η / (1 / m) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) h1
  have h5 : 2 * η / (1 / m) = 2 * η * m := by field_simp
  linarith

private lemma midLe {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 12) :
    log ((2 / 3 - η) / (1 / 2 + η)) ≤ log (4 / 3) := by
  refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

private lemma topLe {η : ℝ} (hη : 0 < η) (hη' : η < 1 / 12) :
    log (1 / (2 / 3 - η)) ≤ log (3 / 2) + 2 * η := by
  have hd : 0 < 2 / 3 - η := by linarith
  have e : 1 / (2 / 3 - η) = 3 / 2 * ((2 / 3) / (2 / 3 - η)) := by field_simp
  rw [e, Real.log_mul (by norm_num) (by positivity)]
  have h2 := Real.log_le_sub_one_of_pos (show 0 < (2 / 3) / (2 / 3 - η) by positivity)
  have h3 : (2 / 3 : ℝ) / (2 / 3 - η) - 1 = η / (2 / 3 - η) := by
    rw [div_sub_one hd.ne']; congr 1; ring
  have h4 : η / (2 / 3 - η) ≤ 2 * η := by
    rw [div_le_iff₀ hd]; nlinarith
  linarith

private lemma logThreeHalf : log (4 / 3) / 2 + log (3 / 2) = log 3 / 2 := by
  have : log (4 / 3 * (3 / 2) ^ 2) = log 3 := by norm_num
  rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at this
  push_cast at this
  linarith

private lemma rhoTermNonneg (j : ℕ) : 0 ≤ rhoTerm j := by
  unfold rhoTerm
  refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
  rw [le_div_iff₀ (by positivity)]
  linarith

/-! ### Cota de unión -/

open Classical in
private lemma badDensityLe (hM : MertensSecond) {P n : ℕ} {δ η ε₀ ε₁ : ℝ} (hP : 7 ≤ P)
    (hε₀ : 0 < ε₀) (hε₁ : 0 < ε₁) (hη : 0 < η) (hη12 : η < 1 / 12)
    (hηJ : ∀ j : ℕ, j ≤ n → 2 / (((j + 4 : ℕ) : ℝ) + 1) + η < 2 / ((j + 4 : ℕ) : ℝ) - η)
    (hlow : 2 / ((n : ℝ) + 5) + η ≤ δ)
    (hsmall : ∀ᶠ T : ℕ in atTop, ((sSmall T δ).card : ℝ) ≤ ε₀ * T) :
    ∀ᶠ T : ℕ in atTop, (((Icc T (2 * T)).filter fun t => ¬ Good (F t)).card : ℝ) ≤
      ((∑ _p ∈ (range (P + 1)).filter Nat.Prime, ε₀ / ((P : ℝ) + 1)) + (4 / P + ε₀) + ε₀ +
        (∑ j ∈ range (n + 1), (4 * (1 / 2 : ℝ) ^ (j + 4 - 1) *
          log ((2 / ((j + 4 : ℕ) : ℝ) - η) / (2 / (((j + 4 : ℕ) : ℝ) + 1) + η)) + ε₁)) +
        (∑ j ∈ range (n + 1), (4 * log ((2 / ((j + 4 : ℕ) : ℝ) + η) / (2 / ((j + 4 : ℕ) : ℝ) - η))
          + ε₁)) +
        (1 / 2 * log ((2 / 3 - η) / (1 / 2 + η)) + ε₀) +
        (log (1 / (2 / 3 - η)) + ε₀)) * T := by
  have hP' : (0 : ℝ) < (P : ℝ) + 1 := by positivity
  have h1 : ∀ᶠ T : ℕ in atTop, ∀ p ∈ (range (P + 1)).filter Nat.Prime,
      ((sFix T p).card : ℝ) ≤ ε₀ / ((P : ℝ) + 1) * T :=
    (eventually_all_finset _).2 fun p hp =>
      fixed_prime_bad_density (mem_filter.1 hp).2 (by positivity)
  have h2 : ∀ᶠ T : ℕ in atTop, ((sSq T P).card : ℝ) ≤ (4 / P + ε₀) * T :=
    card_sq_dvd_le hP hε₀
  have h4 : ∀ᶠ T : ℕ in atTop, ∀ j ∈ range (n + 1), ((sBand T (j + 4) η).card : ℝ) ≤
      (4 * (1 / 2 : ℝ) ^ (j + 4 - 1) *
        log ((2 / ((j + 4 : ℕ) : ℝ) - η) / (2 / (((j + 4 : ℕ) : ℝ) + 1) + η)) + ε₁) * T :=
    (eventually_all_finset _).2 fun j hj =>
      card_bad_band_le hM (J := j + 4) (by omega) hε₁ hη
        (hηJ j (by have := mem_range.1 hj; omega))
  have h5 : ∀ᶠ T : ℕ in atTop, ∀ j ∈ range (n + 1), ((sBorder T (j + 4) η).card : ℝ) ≤
      (4 * log ((2 / ((j + 4 : ℕ) : ℝ) + η) / (2 / ((j + 4 : ℕ) : ℝ) - η)) + ε₁) * T := by
    refine (eventually_all_finset _).2 fun j hj => ?_
    have hj' := hηJ j (by have := mem_range.1 hj; omega)
    have hpos : 0 < 2 / (((j + 4 : ℕ) : ℝ) + 1) + η := by positivity
    have hb : 2 / ((j + 4 : ℕ) : ℝ) + η ≤ 1 := by
      have : 2 / ((j + 4 : ℕ) : ℝ) ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]; push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      linarith
    exact card_divisible_range_le hM (a := 2 / ((j + 4 : ℕ) : ℝ) - η)
      (b := 2 / ((j + 4 : ℕ) : ℝ) + η) (by linarith) (by linarith) hb hε₁
  have h6 := card_bad_middle_le hM hε₀ hη hη12
  have h7 := card_bad_top_le hM hε₀ hη (by linarith)
  have h8 := large_primes_good_shift hη
  filter_upwards [h1, h2, hsmall, h4, h5, h6, h7, h8, eventually_ge_atTop 2] with
    T t1 t2 t3 t4 t5 t6 t7 t8 hT
  have hc := badCardLe hT hP hlow t8 (δ := δ)
  have hc' : (((Icc T (2 * T)).filter fun t => ¬ Good (F t)).card : ℝ) ≤
      (∑ p ∈ (range (P + 1)).filter Nat.Prime, ((sFix T p).card : ℝ)) + (sSq T P).card +
        (sSmall T δ).card + (∑ j ∈ range (n + 1), ((sBand T (j + 4) η).card : ℝ)) +
        (∑ j ∈ range (n + 1), ((sBorder T (j + 4) η).card : ℝ)) + (sMid T η).card +
        (sTop T η).card := by exact_mod_cast hc
  have s1 : ∑ p ∈ (range (P + 1)).filter Nat.Prime, ((sFix T p).card : ℝ) ≤
      (∑ _p ∈ (range (P + 1)).filter Nat.Prime, ε₀ / ((P : ℝ) + 1)) * T := by
    rw [Finset.sum_mul]; exact sum_le_sum t1
  have s4 : ∑ j ∈ range (n + 1), ((sBand T (j + 4) η).card : ℝ) ≤
      (∑ j ∈ range (n + 1), (4 * (1 / 2 : ℝ) ^ (j + 4 - 1) *
          log ((2 / ((j + 4 : ℕ) : ℝ) - η) / (2 / (((j + 4 : ℕ) : ℝ) + 1) + η)) + ε₁)) * T := by
    rw [Finset.sum_mul]; exact sum_le_sum t4
  have s5 : ∑ j ∈ range (n + 1), ((sBorder T (j + 4) η).card : ℝ) ≤
      (∑ j ∈ range (n + 1), (4 * log ((2 / ((j + 4 : ℕ) : ℝ) + η) / (2 / ((j + 4 : ℕ) : ℝ) - η))
          + ε₁)) * T := by
    rw [Finset.sum_mul]; exact sum_le_sum t5
  have u6 : ((sMid T η).card : ℝ) ≤ (1 / 2 * log ((2 / 3 - η) / (1 / 2 + η)) + ε₀) * T := t6
  have u7 : ((sTop T η).card : ℝ) ≤ (log (1 / (2 / 3 - η)) + ε₀) * T := t7
  linarith

theorem densityClaim_of_mertens (hM : MertensSecond) : DensityClaim := by
  intro ε hε
  set ε₀ : ℝ := ε / 100 with hε₀def
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨δ, hδ, hsmall⟩ := small_primes_bad hM hε₀
  set P : ℕ := max 7 ⌈4 / ε₀⌉₊ with hPdef
  have hP7 : 7 ≤ P := le_max_left _ _
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (by omega : 0 < P)
  have hP4 : 4 / (P : ℝ) ≤ ε₀ := by
    have h : 4 / ε₀ ≤ (P : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ hε₀] at h
    rw [div_le_iff₀ hP0]; linarith
  set n : ℕ := ⌈4 / δ⌉₊ with hndef
  have hn : 2 / ((n : ℝ) + 5) ≤ δ / 2 := by
    have h : 4 / δ ≤ (n : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ hδ] at h
    rw [div_le_iff₀ (by positivity)]; nlinarith
  set m : ℝ := (n : ℝ) + 4 with hm
  have hm4 : 4 ≤ m := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hm0 : 0 < m := by linarith
  obtain ⟨η, hη0, hηδ, hη2, hη3, hη4⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ δ / 2 ∧
      η ≤ 1 / (2 * m * (m + 1)) ∧ η ≤ ε₀ / (8 * m ^ 2) ∧ η ≤ ε₀ / 3 :=
    ⟨min (δ / 2) (min (1 / (2 * m * (m + 1))) (min (ε₀ / (8 * m ^ 2)) (ε₀ / 3))),
      by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _),
      ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)⟩
  have hη12 : η < 1 / 12 := by
    have : 1 / (2 * m * (m + 1)) ≤ 1 / 40 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith
  have hηm : η ≤ 1 / m := by
    refine hη2.trans (one_div_le_one_div_of_le hm0 ?_)
    nlinarith
  have hηJ : ∀ j : ℕ, j ≤ n →
      2 / (((j + 4 : ℕ) : ℝ) + 1) + η < 2 / ((j + 4 : ℕ) : ℝ) - η := by
    intro j hj
    have hjr : (j : ℝ) ≤ n := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    push_cast
    have e : 2 / ((j : ℝ) + 4) - 2 / ((j : ℝ) + 4 + 1) = 2 / (((j : ℝ) + 4) * ((j : ℝ) + 4 + 1)) := by
      field_simp; ring
    have h1 : 1 / (2 * m * (m + 1)) ≤ 1 / (2 * (((j : ℝ) + 4) * ((j : ℝ) + 4 + 1))) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h2 : 2 / (((j : ℝ) + 4) * ((j : ℝ) + 4 + 1)) =
        4 * (1 / (2 * (((j : ℝ) + 4) * ((j : ℝ) + 4 + 1)))) := by
      field_simp; ring
    have h3 : 0 < 1 / (2 * (((j : ℝ) + 4) * ((j : ℝ) + 4 + 1))) := by positivity
    linarith
  have hlow : 2 / ((n : ℝ) + 5) + η ≤ δ := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set ε₁ : ℝ := ε₀ / ((n : ℝ) + 1) with hε₁def
  have hε₁ : 0 < ε₁ := by positivity
  have hev := badDensityLe hM hP7 hε₀ hε₁ hη0 hη12 hηJ hlow hsmall
  -- constants
  have hS1 : ∑ _p ∈ (range (P + 1)).filter Nat.Prime, ε₀ / ((P : ℝ) + 1) ≤ ε₀ := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : (((range (P + 1)).filter Nat.Prime).card : ℝ) ≤ (P : ℝ) + 1 := by
      exact_mod_cast (card_filter_le _ _).trans (card_range _).le
    calc _ ≤ ((P : ℝ) + 1) * (ε₀ / ((P : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ε₀ := by field_simp
  have hS2 : ∑ j ∈ range (n + 1), (4 * (1 / 2 : ℝ) ^ (j + 4 - 1) *
      log ((2 / ((j + 4 : ℕ) : ℝ) - η) / (2 / (((j + 4 : ℕ) : ℝ) + 1) + η)) + ε₁) ≤
      4 * ∑' j : ℕ, rhoTerm j + ε₀ := by
    rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
    have hb : ∑ j ∈ range (n + 1), 4 * (1 / 2 : ℝ) ^ (j + 4 - 1) *
        log ((2 / ((j + 4 : ℕ) : ℝ) - η) / (2 / (((j + 4 : ℕ) : ℝ) + 1) + η)) ≤
        ∑ j ∈ range (n + 1), 4 * rhoTerm j :=
      sum_le_sum fun j hj => bandTermLe j hη0 (hηJ j (by have := mem_range.1 hj; omega))
    rw [← Finset.mul_sum] at hb
    have ht : ∑ j ∈ range (n + 1), rhoTerm j ≤ ∑' j : ℕ, rhoTerm j :=
      Summable.sum_le_tsum _ (fun j _ => rhoTermNonneg j) summable_rhoTerm
    have : ((n + 1 : ℕ) : ℝ) * ε₁ = ε₀ := by
      rw [hε₁def]; push_cast; field_simp
    linarith
  have hS3 : ∑ j ∈ range (n + 1), (4 * log ((2 / ((j + 4 : ℕ) : ℝ) + η) /
      (2 / ((j + 4 : ℕ) : ℝ) - η)) + ε₁) ≤ ε₀ + ε₀ := by
    rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
    have hb : ∑ j ∈ range (n + 1), 4 * log ((2 / ((j + 4 : ℕ) : ℝ) + η) /
        (2 / ((j + 4 : ℕ) : ℝ) - η)) ≤ ∑ _j ∈ range (n + 1), 4 * (2 * η * m) := by
      refine sum_le_sum fun j hj => ?_
      have hjn := mem_range.1 hj
      have hjr : (j : ℝ) + 1 ≤ n + 1 := by exact_mod_cast hjn
      have := borderTermLe (x := ((j + 4 : ℕ) : ℝ)) (m := m) (η := η)
        (by push_cast; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
        (by push_cast; rw [hm]; linarith) hη0 hηm
      linarith
    rw [Finset.sum_const, card_range, nsmul_eq_mul] at hb
    have h1 : ((n + 1 : ℕ) : ℝ) * (4 * (2 * η * m)) ≤ ε₀ := by
      have hn1m : ((n + 1 : ℕ) : ℝ) ≤ m := by push_cast; rw [hm]; linarith
      have : η * (8 * m ^ 2) ≤ ε₀ := by rwa [le_div_iff₀ (by positivity)] at hη3
      calc _ ≤ m * (4 * (2 * η * m)) := mul_le_mul_of_nonneg_right hn1m (by positivity)
        _ = η * (8 * m ^ 2) := by ring
        _ ≤ ε₀ := this
    have : ((n + 1 : ℕ) : ℝ) * ε₁ = ε₀ := by
      rw [hε₁def]; push_cast; field_simp
    linarith
  have hmid := midLe hη0 hη12
  have htop := topLe hη0 hη12
  have hlog := logThreeHalf
  have hK : ((∑ _p ∈ (range (P + 1)).filter Nat.Prime, ε₀ / ((P : ℝ) + 1)) + (4 / P + ε₀) + ε₀ +
        (∑ j ∈ range (n + 1), (4 * (1 / 2 : ℝ) ^ (j + 4 - 1) *
          log ((2 / ((j + 4 : ℕ) : ℝ) - η) / (2 / (((j + 4 : ℕ) : ℝ) + 1) + η)) + ε₁)) +
        (∑ j ∈ range (n + 1), (4 * log ((2 / ((j + 4 : ℕ) : ℝ) + η) / (2 / ((j + 4 : ℕ) : ℝ) - η))
          + ε₁)) +
        (1 / 2 * log ((2 / 3 - η) / (1 / 2 + η)) + ε₀) +
        (log (1 / (2 / 3 - η)) + ε₀)) ≤ 1 - rho + ε / 2 := by
    unfold rho
    rw [hε₀def] at hS1 hS2 hS3 hP4 hη4 ⊢
    linarith
  filter_upwards [hev, eventually_ge_atTop 1] with T hT hT1
  have hsum := Finset.card_filter_add_card_filter_not (s := Icc T (2 * T))
    (fun t => Good (F t))
  have hcard : (Icc T (2 * T)).card = T + 1 := by simp only [Nat.card_Icc]; omega
  rw [hcard] at hsum
  have hsumR : ((((Icc T (2 * T)).filter fun t => Good (F t)).card : ℕ) : ℝ) +
      (((Icc T (2 * T)).filter fun t => ¬ Good (F t)).card : ℕ) = (T : ℝ) + 1 := by
    exact_mod_cast hsum
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hKT := mul_le_mul_of_nonneg_right hK hT0
  have := rho_pos
  nlinarith

/-- Erdős #727 para `k = 2`, condicionado al segundo teorema de Mertens. -/
theorem statement_of_mertens (hM : MertensSecond) : Statement :=
  statement_of_densityClaim (densityClaim_of_mertens hM)

end Proofs.Erdos727

end
