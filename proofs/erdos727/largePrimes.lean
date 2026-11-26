module

public import proofs.erdos727.digits
public import proofs.erdos727.analytic.primeSums
public import proofs.erdos727.fixedPrimes
public import proofs.erdos727.kummer

/-!
# Sección 8 de la nota: primos por encima de `√T`

Con `t ∈ [T, 2T]` (la nota usa `m = 6t + 5 ∈ [X, 2X]`, así que `X ≍ 6T`).

* `large_primes_good_shift`: si `p > T^(1/2+η)` divide a `2t+1`, `3t+4` o `t+1`, el
  cofactor es pequeño y `p² ∣ C(2n, n)` (ecuación (25), casos `c = −2, 3, 1`).
* `card_no_carry_three_le`: para `√T ≤ p ≤ T^(2/3−η)`, `{F(t)/p³}` se equidistribuye en
  cada clase `t ≡ t₀ (mod p)` (ecuación (24)); así hay como mucho `(1/2 + ε)·L` valores
  de `s` sin acarreo en la posición 3.
* `card_bad_middle_le`: los `t` que fallan en algún `p ∈ (T^(1/2+η), T^(2/3−η)]` que
  divide a `6t + 5` son como mucho `(½·log((2/3−η)/(1/2+η)) + ε)·T` (ecuación (28)).
* `card_bad_top_le`: los `t` con algún primo `p > T^(2/3−η)` en `6t + 5` son como mucho
  `(log(1/(2/3−η)) + ε)·T` (ecuación (27)).
-/

@[expose] public section

namespace Proofs.Erdos727

open Finset Filter Real

theorem large_primes_good_shift {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℕ in atTop, ∀ t ∈ Icc T (2 * T), ∀ p : ℕ, p.Prime → (T : ℝ) ^ (1 / 2 + η) < p →
      (p ∣ 2 * t + 1 ∨ p ∣ 3 * t + 4 ∨ p ∣ t + 1) → p ^ 2 ∣ (2 * F t).choose (F t) := by
  have h2η : 0 < 2 * η := by linarith
  have hev := ((tendsto_rpow_atTop h2η).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 100
  filter_upwards [hev, eventually_ge_atTop 1] with T hT hT1 t ht p hp hpT hdvd
  simp only [Function.comp] at hT
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hsq : ((T : ℝ) ^ (1 / 2 + η)) ^ 2 < (p : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hpT (Real.rpow_nonneg hT0 _) (by norm_num)
  have hTT : ((T : ℝ) ^ (1 / 2 + η)) ^ 2 = T * (T : ℝ) ^ (2 * η) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0]
    have : (1 / 2 + η) * ((2 : ℕ) : ℝ) = 1 + 2 * η := by push_cast; ring
    rw [this, Real.rpow_add' hT0 (by linarith), Real.rpow_one]
  have hpN : 100 * T < p ^ 2 := by
    have hlt : (100 : ℝ) * T < (p : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hT hT0
      linarith
    exact_mod_cast hlt
  have hmem := Finset.mem_Icc.1 ht
  have hp7 : 7 ≤ p := by
    by_contra h
    have : p ≤ 6 := by omega
    nlinarith
  rcases hdvd with ⟨a, ha⟩ | ⟨a, ha⟩ | ⟨a, ha⟩
  · have ha' : 2 * t + 1 = a * p := by rw [ha, mul_comm]
    refine sq_dvd_of_dvd_two_mul_add_one hp hp7 ha' ?_
    by_contra h
    have h1 : p ≤ 5 * a := by omega
    have h2 : p * p ≤ 5 * a * p := Nat.mul_le_mul_right p h1
    nlinarith
  · have ha' : 3 * t + 4 = a * p := by rw [ha, mul_comm]
    refine sq_dvd_of_dvd_three_mul_add_four hp hp7 ha' ?_
    by_contra h
    have h1 : p ≤ 10 * a := by omega
    have h2 : p * p ≤ 10 * a * p := Nat.mul_le_mul_right p h1
    nlinarith
  · have ha' : t + 1 = a * p := by rw [ha, mul_comm]
    refine sq_dvd_of_dvd_add_one hp hp7 ha' ?_
    by_contra h
    have h1 : p ≤ 2 * a := by omega
    have h2 : p * p ≤ 2 * a * p := Nat.mul_le_mul_right p h1
    nlinarith

theorem phaseThreeEq (h : ℤ) (p t₀ s : ℕ) (hp : (p : ℝ) ≠ 0) :
    (h : ℝ) * ((F (t₀ + p * s) : ℝ) / (p : ℝ) ^ 3) =
      ((6 * h / p) * (s : ℝ) ^ 2 + (h * (12 * t₀ + 11) / (p : ℝ) ^ 2) * s) +
        h * (F t₀ : ℝ) / (p : ℝ) ^ 3 := by
  unfold F
  push_cast
  field_simp
  ring

theorem normSumPhaseThree (h : ℤ) (p t₀ S L : ℕ) (hp : (p : ℝ) ≠ 0) :
    ‖∑ s ∈ Ico S (S + L), e ((h : ℝ) * ((F (t₀ + p * s) : ℝ) / (p : ℝ) ^ 3))‖ =
      ‖∑ s ∈ Ico S (S + L),
        e ((6 * h / p) * (s : ℝ) ^ 2 + (h * (12 * t₀ + 11) / (p : ℝ) ^ 2) * s)‖ := by
  have key : ∀ s : ℕ, e ((h : ℝ) * ((F (t₀ + p * s) : ℝ) / (p : ℝ) ^ 3)) =
      e ((h : ℝ) * (F t₀ : ℝ) / (p : ℝ) ^ 3) *
        e ((6 * h / p) * (s : ℝ) ^ 2 + (h * (12 * t₀ + 11) / (p : ℝ) ^ 2) * s) := by
    intro s
    rw [phaseThreeEq h p t₀ s hp, add_comm, e_add]
  rw [Finset.sum_congr rfl (fun s _ => key s), ← Finset.mul_sum, norm_mul, norm_e, one_mul]

theorem normSumThreeLe (h : ℤ) (hh : h ≠ 0) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ T₀ : ℝ, ∀ T : ℕ, T₀ ≤ T → ∀ p : ℕ, p.Prime → (T : ℝ) ^ (1 / 2 : ℝ) ≤ p →
      (p : ℝ) ≤ (T : ℝ) ^ (2 / 3 - η) → ∀ t₀ S L : ℕ, (T : ℝ) / (2 * p) ≤ L →
        ‖∑ s ∈ Ico S (S + L), e ((h : ℝ) * ((F (t₀ + p * s) : ℝ) / (p : ℝ) ^ 3))‖ ≤ δ * L := by
  set H : ℝ := |(h : ℝ)| with hH
  have hH1 : 1 ≤ H := by
    have := Int.one_le_abs hh
    rw [hH, ← Int.cast_abs]
    exact_mod_cast this
  have h3η : 0 < 3 * η := by linarith
  have hev : ∀ᶠ X : ℝ in Filter.atTop, 1 ≤ X ∧ 48 * H ≤ X ^ (1 / 2 : ℝ) ∧
      1728 * H * (1 + (2 : ℕ) * Real.log X) ≤ δ ^ 2 * X ^ (1 / 2 : ℝ) ∧
      7056 * (1 + (2 : ℕ) * Real.log X) ≤ δ ^ 2 * X ^ (3 * η) := by
    have e2 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually_ge_atTop (48 * H)
    have e3 := eventuallyOneAddLogLe 2 (c₁ := 1728 * H) (c₂ := δ ^ 2) (a := 1 / 2)
      (by positivity) (by positivity) (by norm_num)
    have e4 := eventuallyOneAddLogLe 2 (c₁ := 7056) (c₂ := δ ^ 2) (a := 3 * η)
      (by norm_num) (by positivity) h3η
    filter_upwards [Filter.eventually_ge_atTop 1, e2, e3, e4] with X h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨T₀, fun T hT p hp hp1 hp2 t₀ S L hL => ?_⟩
  obtain ⟨hX1, hE2, hE3, hE4⟩ := hT₀ (T : ℝ) hT
  have hXpos : (0 : ℝ) < T := by linarith
  have hP2 : 2 ≤ p := hp.two_le
  have hP : (2 : ℝ) ≤ p := by exact_mod_cast hP2
  have hPpos : (0 : ℝ) < p := by linarith
  rw [normSumPhaseThree h p t₀ S L hPpos.ne']
  have hpX : (p : ℝ) ≤ T := by
    refine hp2.trans ?_
    have := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 2 / 3 - η ≤ 1)
    simpa using this
  have hApos : (6 * (h : ℝ) / p) ≠ 0 := by
    have : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    positivity
  have hAabs : 2 * |6 * (h : ℝ) / p| = 12 * H / p := by
    rw [abs_div, abs_mul, abs_of_pos hPpos, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    field_simp
    ring
  have hpH : 48 * H ≤ p := hE2.trans hp1
  have hpow : (p : ℝ) ^ (2 + 1) ≤ (T : ℝ) ^ (2 - 3 * η) := by
    calc (p : ℝ) ^ (2 + 1) ≤ ((T : ℝ) ^ (2 / 3 - η)) ^ (2 + 1) :=
          pow_le_pow_left₀ hPpos.le hp2 _
      _ = (T : ℝ) ^ (2 - 3 * η) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
          congr 1
          push_cast
          ring
  have hE4' : 7056 * (1 + (2 : ℕ) * Real.log T) * (T : ℝ) ^ (2 - 3 * η) ≤ δ ^ 2 * (T : ℝ) ^ 2 := by
    have hn : 0 ≤ (T : ℝ) ^ (2 - 3 * η) := Real.rpow_nonneg hXpos.le _
    have hXe : (T : ℝ) ^ (3 * η) * (T : ℝ) ^ (2 - 3 * η) = (T : ℝ) ^ 2 := by
      rw [← Real.rpow_add hXpos]; norm_num [Real.rpow_two]
    calc 7056 * (1 + (2 : ℕ) * Real.log T) * (T : ℝ) ^ (2 - 3 * η)
        ≤ δ ^ 2 * (T : ℝ) ^ (3 * η) * (T : ℝ) ^ (2 - 3 * η) :=
          mul_le_mul_of_nonneg_right hE4 hn
      _ = δ ^ 2 * (T : ℝ) ^ 2 := by rw [mul_assoc, hXe]
  have hA3 : 2 * |6 * (h : ℝ) / p| ≤ 1 / 4 := by
    rw [hAabs, div_le_iff₀ hPpos]
    linarith
  refine quadBound (j₁ := 1) (H := H) hδ hP2 (by norm_num) hX1 hpX ?_ hAabs.le hA3 hpow ?_
    (hE3.trans (mul_le_mul_of_nonneg_left hp1 (by positivity))) hE4'
  · rw [hAabs, pow_one]
    exact div_le_div_of_nonneg_right (by linarith) hPpos.le
  · refine le_trans ?_ hL
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

theorem card_no_carry_three_le {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ T₀ : ℝ, ∀ T : ℕ, T₀ ≤ T → ∀ p : ℕ, p.Prime → (T : ℝ) ^ (1 / 2 : ℝ) ≤ p →
      (p : ℝ) ≤ (T : ℝ) ^ (2 / 3 - η) → ∀ t₀ S L : ℕ, (T : ℝ) / (2 * p) ≤ L →
        (((Ico S (S + L)).filter fun s => 2 * (F (t₀ + p * s) % p ^ 3) < p ^ 3).card : ℝ)
          ≤ (1 / 2 + ε) * L := by
  obtain ⟨K, δ, hδ, hK, hbox⟩ := card_box_le 1 hε
  have key : ∀ᶠ T : ℝ in Filter.atTop, ∀ k ∈ K, ∀ T' : ℕ, T = T' → ∀ p : ℕ, p.Prime →
      (T' : ℝ) ^ (1 / 2 : ℝ) ≤ p → (p : ℝ) ≤ (T' : ℝ) ^ (2 / 3 - η) →
      ∀ t₀ S L : ℕ, (T' : ℝ) / (2 * p) ≤ L →
        ‖∑ s ∈ Ico S (S + L), e ((k 0 : ℝ) * ((F (t₀ + p * s) : ℝ) / (p : ℝ) ^ 3))‖ ≤ δ * L := by
    refine (Filter.eventually_all_finset K).2 fun k hk => ?_
    obtain ⟨T₀, hT₀⟩ := normSumThreeLe (k 0) (fun h0 => hK k hk (funext fun i => by
      rw [Subsingleton.elim i 0]; exact h0)) hδ hη
    refine Filter.eventually_atTop.2 ⟨T₀, fun T hT T' hTT' => ?_⟩
    subst hTT'
    exact hT₀ T' hT
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 key
  refine ⟨T₀, fun T hT p hp h1 h2 t₀ S L h3 => ?_⟩
  have hb := hbox (Ico S (S + L)) (fun s _ => (F (t₀ + p * s) : ℝ) / (p : ℝ) ^ 3)
    (fun k hk => by
      have := hT₀ (T : ℝ) hT k hk T rfl p hp h1 h2 t₀ S L h3
      simpa using this)
  have hcard : (Ico S (S + L)).card = L := by simp
  have hfilter : (Ico S (S + L)).filter (fun s => 2 * (F (t₀ + p * s) % p ^ 3) < p ^ 3) =
      (Ico S (S + L)).filter (fun s => ∀ j : Fin 1,
        Int.fract ((fun (s : ℕ) (_ : Fin 1) => (F (t₀ + p * s) : ℝ) / (p : ℝ) ^ 3) s j) < 1 / 2) := by
    refine Finset.filter_congr fun s _ => ?_
    rw [Fin.forall_fin_one]
    exact two_mul_mod_lt_iff _ _ _ hp.pos
  rw [hfilter]
  rw [hcard] at hb
  rw [pow_one] at hb
  exact hb

theorem noCarryThree {T p t : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hp3 : p ^ 3 ≤ T ^ 2)
    (ht : T ≤ t) (hd : p ∣ 6 * t + 5)
    (hv : ((2 * F t).choose (F t)).factorization p < 2) : 2 * (F t % p ^ 3) < p ^ 3 := by
  by_contra hc
  push Not at hc
  have hdv : p ∣ F t + 2 := by
    rw [family_add_two]
    exact Dvd.dvd.mul_left hd _
  have c1 : p ≤ 2 * (F t % p) := carry_one_of_dvd_add_two (by omega) hdv
  have hFt : t ^ 2 ≤ F t := by unfold F; nlinarith
  have hj : p ^ 3 ≤ 2 * F t := by
    have : T ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left ht 2
    omega
  have h2 := two_le_factorization_choose hp (le_refl 1) (by norm_num : 1 < 3) hj
    (by simpa using c1) hc
  have hC : (2 * F t).choose (F t) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have := (hp.pow_dvd_iff_le_factorization hC).1 h2
  omega

theorem cardBadPrime {T p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hpT : p ≤ T) (hp3 : p ^ 3 ≤ T ^ 2)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hno : ∀ t₀ S L : ℕ, (T : ℝ) / (2 * p) ≤ L →
      (((Ico S (S + L)).filter fun s => 2 * (F (t₀ + p * s) % p ^ 3) < p ^ 3).card : ℝ)
        ≤ (1 / 2 + ε₁) * L) :
    ((((Icc T (2 * T)).filter fun t =>
      p ∣ 6 * t + 5 ∧ ((2 * F t).choose (F t)).factorization p < 2).card : ℕ) : ℝ) ≤
      (1 / 2 + ε₁) * ((T / p + 1 : ℕ) : ℝ) := by
  have hppos : 0 < p := hp.pos
  have hL0 : (0 : ℝ) ≤ (1 / 2 + ε₁) * ((T / p + 1 : ℕ) : ℝ) := by positivity
  by_cases hemp : ((Icc T (2 * T)).filter fun t =>
      p ∣ 6 * t + 5 ∧ ((2 * F t).choose (F t)).factorization p < 2) = ∅
  · rw [hemp]; simpa using hL0
  obtain ⟨t₁, ht₁⟩ := Finset.nonempty_iff_ne_empty.2 hemp
  simp only [mem_filter, mem_Icc] at ht₁
  set t₀ := t₁ % p with ht₀
  have ht₀p : t₀ < p := Nat.mod_lt _ hppos
  set S := (T - t₀ + p - 1) / p with hS
  set L := T / p + 1 with hLdef
  have hcop : Nat.Coprime p 6 := (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => by
    have := Nat.le_of_dvd (by norm_num) h
    omega)
  have hSa : T - t₀ ≤ p * S := by
    have h1 : p * S + (T - t₀ + p - 1) % p = T - t₀ + p - 1 := Nat.div_add_mod _ _
    have h2 := Nat.mod_lt (T - t₀ + p - 1) hppos
    omega
  have hTp := Nat.div_add_mod T p
  have hTp' := Nat.mod_lt T hppos
  have hmem : ∀ t : ℕ, t ∈ ((Icc T (2 * T)).filter fun t =>
      p ∣ 6 * t + 5 ∧ ((2 * F t).choose (F t)).factorization p < 2) →
      t₀ + p * (t / p) = t ∧ t / p ∈ Ico S (S + L) ∧
        2 * (F (t₀ + p * (t / p)) % p ^ 3) < p ^ 3 := by
    intro t ht
    simp only [mem_filter, mem_Icc] at ht
    obtain ⟨⟨htT, ht2⟩, hd, hv⟩ := ht
    have hmod : t % p = t₀ := by
      have h1 : 6 * t + 5 ≡ 6 * t₁ + 5 [MOD p] :=
        ((Nat.modEq_zero_iff_dvd.2 hd).trans (Nat.modEq_zero_iff_dvd.2 ht₁.2.1).symm)
      have h2 : 6 * t ≡ 6 * t₁ [MOD p] := Nat.ModEq.add_right_cancel' 5 h1
      exact Nat.ModEq.cancel_left_of_coprime (by simpa using hcop) h2
    have htdec := Nat.mod_add_div t p
    rw [hmod] at htdec
    refine ⟨htdec, ?_, ?_⟩
    · rw [mem_Ico]
      constructor
      · have : (T - t₀ + p - 1) / p < t / p + 1 := by
          rw [Nat.div_lt_iff_lt_mul hppos]
          have : p * (t / p + 1) = p * (t / p) + p := by ring
          rw [mul_comm] at this
          omega
        omega
      · by_contra hlt
        push Not at hlt
        have h1 : p * (S + L) ≤ p * (t / p) := Nat.mul_le_mul_left p hlt
        have h2 : p * (S + L) = p * S + p * (T / p) + p := by rw [hLdef]; ring
        omega
    · rw [htdec]
      exact noCarryThree hp hp7 hp3 htT hd hv
  have hsub : ((Icc T (2 * T)).filter fun t =>
      p ∣ 6 * t + 5 ∧ ((2 * F t).choose (F t)).factorization p < 2) ⊆
      ((Ico S (S + L)).filter fun s => 2 * (F (t₀ + p * s) % p ^ 3) < p ^ 3).image
        (fun s => t₀ + p * s) := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := hmem t ht
    rw [mem_image]
    exact ⟨t / p, mem_filter.2 ⟨h2, h3⟩, h1⟩
  have hLge : (T : ℝ) / (2 * p) ≤ L := by
    have hlt : T < p * L := Nat.lt_mul_div_succ T hppos
    have hlt' : (T : ℝ) < p * L := by exact_mod_cast hlt
    have hP : (0 : ℝ) < p := by exact_mod_cast hppos
    rw [div_le_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  calc _ ≤ ((((Ico S (S + L)).filter fun s => 2 * (F (t₀ + p * s) % p ^ 3) < p ^ 3).image
        (fun s => t₀ + p * s)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ (((Ico S (S + L)).filter fun s => 2 * (F (t₀ + p * s) % p ^ 3) < p ^ 3).card : ℝ) := by
        exact_mod_cast Finset.card_image_le
    _ ≤ _ := hno t₀ S L hLge

open Classical in
theorem card_bad_middle_le (hM : MertensSecond) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hη' : η < 1 / 12) :
    ∀ᶠ T : ℕ in atTop, (((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ (T : ℝ) ^ (1 / 2 + η) < p ∧ (p : ℝ) ≤ (T : ℝ) ^ (2 / 3 - η) ∧
        p ∣ 6 * t + 5 ∧ ((2 * F t).choose (F t)).factorization p < 2).card : ℝ)
      ≤ (1 / 2 * log ((2 / 3 - η) / (1 / 2 + η)) + ε) * T := by
  have hα : 0 < 1 / 2 + η := by linarith
  have hαβ : 1 / 2 + η < 2 / 3 - η := by linarith
  have hβ : 2 / 3 - η ≤ 1 := by linarith
  set Λ : ℝ := log ((2 / 3 - η) / (1 / 2 + η)) with hΛ
  have hΛ0 : 0 ≤ Λ := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hα]; linarith
  set ε₁ : ℝ := min 1 (ε / (2 * (Λ + 1))) with hε₁
  have hε₁pos : 0 < ε₁ := lt_min one_pos (by positivity)
  have hε₁1 : ε₁ ≤ 1 := min_le_left _ _
  have hε₁2 : ε₁ * (Λ + 1) ≤ ε / 2 := by
    calc ε₁ * (Λ + 1) ≤ ε / (2 * (Λ + 1)) * (Λ + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ε / 2 := by field_simp
  obtain ⟨T₀, hT₀⟩ := card_no_carry_three_le hε₁pos hη
  have hcomb : (1 / 2 + ε₁) * (Λ + ε / 3) ≤ 1 / 2 * Λ + ε := by nlinarith
  filter_upwards [sum_primes_Ioc_rpow_le hM (α := 1 / 2 + η) (β := 2 / 3 - η) (ε := ε / 3) hα
      hαβ hβ (by linarith),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 7,
    eventually_ge_atTop ⌈T₀⌉₊, eventually_ge_atTop 1] with T h1 h7 hT hT1
  simp only [Function.comp] at h7
  have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hTT₀ : T₀ ≤ T := (Nat.le_ceil T₀).trans (by exact_mod_cast hT)
  set a : ℝ := (T : ℝ) ^ (1 / 2 + η) with ha
  set b : ℝ := (T : ℝ) ^ (2 / 3 - η) with hb
  have ha0 : 0 ≤ a := Real.rpow_nonneg hT0 _
  have hb0 : 0 ≤ b := Real.rpow_nonneg hT0 _
  have haT : (T : ℝ) ^ (1 / 2 : ℝ) ≤ a :=
    Real.rpow_le_rpow_of_exponent_le hT1' (by linarith)
  set P := (Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime with hP
  have hsub : ((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ a < p ∧ (p : ℝ) ≤ b ∧ p ∣ 6 * t + 5 ∧
        ((2 * F t).choose (F t)).factorization p < 2) ⊆
      P.biUnion fun p => (Icc T (2 * T)).filter fun t =>
        p ∣ 6 * t + 5 ∧ ((2 * F t).choose (F t)).factorization p < 2 := by
    intro t ht
    simp only [mem_filter] at ht
    obtain ⟨htI, p, hp, hap, hpb, hpd, hv⟩ := ht
    simp only [mem_biUnion, hP, mem_filter, mem_Ioc]
    exact ⟨p, ⟨⟨(Nat.floor_lt ha0).2 hap, Nat.le_floor hpb⟩, hp⟩, htI, hpd, hv⟩
  have hper : ∀ p ∈ P, ((((Icc T (2 * T)).filter fun t =>
        p ∣ 6 * t + 5 ∧ ((2 * F t).choose (F t)).factorization p < 2).card : ℕ) : ℝ) ≤
      (1 / 2 + ε₁) * ((T / p + 1 : ℕ) : ℝ) := by
    intro p hpP
    simp only [hP, mem_filter, mem_Ioc] at hpP
    obtain ⟨⟨hlo, hhi⟩, hp⟩ := hpP
    have hap : a < p := lt_of_lt_of_le (Nat.lt_floor_add_one a) (by exact_mod_cast hlo)
    have hpb : (p : ℝ) ≤ b := (Nat.cast_le.2 hhi).trans (Nat.floor_le hb0)
    have hp7 : 7 ≤ p := by
      have : (7 : ℝ) < p := lt_of_le_of_lt (h7.trans haT) hap
      exact_mod_cast this.le
    have hbT : b ≤ T := by
      simpa using Real.rpow_le_rpow_of_exponent_le hT1' (by linarith : 2 / 3 - η ≤ 1)
    have hpT : p ≤ T := by exact_mod_cast hpb.trans hbT
    have hp3 : p ^ 3 ≤ T ^ 2 := by
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      have h3 : (p : ℝ) ^ 3 ≤ (T : ℝ) ^ 2 := by
        calc (p : ℝ) ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ hp0 hpb 3
          _ = (T : ℝ) ^ (2 - 3 * η) := by
              rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul hT0]
              congr 1
              push_cast
              ring
          _ ≤ (T : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hT1' (by linarith)
          _ = (T : ℝ) ^ 2 := by norm_cast
      exact_mod_cast h3
    refine cardBadPrime hp hp7 hpT hp3 hε₁pos ?_
    intro t₀ S L hL
    exact hT₀ T hTT₀ p hp (haT.trans hap.le) hpb t₀ S L hL
  have hcard : ((((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ a < p ∧ (p : ℝ) ≤ b ∧ p ∣ 6 * t + 5 ∧
        ((2 * F t).choose (F t)).factorization p < 2).card : ℕ) : ℝ) ≤
      (1 / 2 + ε₁) * sumPrimesIoc a b (fun p => ((T / p + 1 : ℕ) : ℝ)) := by
    refine (Nat.cast_le.2 ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans ?_
    push_cast
    rw [sumPrimesIoc, Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => by
      have := hper p hp
      push_cast at this
      exact this
  refine hcard.trans ?_
  have h1' : sumPrimesIoc a b (fun p => ((T / p + 1 : ℕ) : ℝ)) ≤ (Λ + ε / 3) * T := h1
  calc _ ≤ (1 / 2 + ε₁) * ((Λ + ε / 3) * T) :=
        mul_le_mul_of_nonneg_left h1' (by positivity)
    _ = ((1 / 2 + ε₁) * (Λ + ε / 3)) * T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcomb hT0

open Classical in
theorem card_bad_top_le (hM : MertensSecond) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hη' : η < 2 / 3) :
    ∀ᶠ T : ℕ in atTop, (((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ (T : ℝ) ^ (2 / 3 - η) < p ∧ p ∣ 6 * t + 5).card : ℝ)
      ≤ (log (1 / (2 / 3 - η)) + ε) * T := by
  have hα : 0 < 2 / 3 - η := by linarith
  filter_upwards [sum_primes_Ioc_rpow_le hM (α := 2 / 3 - η) (β := 1) (ε := ε / 2) hα
      (by linarith) le_rfl (by linarith),
    sum_primes_Ioc_linear_le hM (C := 13) (ε := ε / 2) (by norm_num) (by linarith),
    eventually_ge_atTop 5] with T h1 h2 hT5
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hdiv : ∀ p : ℕ, p.Prime →
      (((Icc T (2 * T)).filter fun t => p ∣ 6 * t + 5).card : ℝ) ≤ ((T / p + 1 : ℕ) : ℝ) := by
    intro p hp
    have := card_dvd_linear_le hp 0 T 6 5 (fun h6 h5 => by
      have : p ∣ 1 := (Nat.dvd_add_right h5).1 (by simpa using h6)
      exact hp.one_lt.ne' (Nat.dvd_one.1 this))
    simp only [zero_add, pow_one] at this
    exact_mod_cast this
  set a : ℝ := (T : ℝ) ^ (2 / 3 - η) with ha
  have ha0 : 0 ≤ a := Real.rpow_nonneg hT0 _
  set P1 := (Ioc ⌊a⌋₊ ⌊(T : ℝ) ^ (1 : ℝ)⌋₊).filter Nat.Prime with hP1
  set P2 := (Ioc ⌊(T : ℝ)⌋₊ ⌊13 * (T : ℝ)⌋₊).filter Nat.Prime with hP2
  have hfl1 : ⌊(T : ℝ) ^ (1 : ℝ)⌋₊ = T := by simp
  have hfl2 : ⌊(T : ℝ)⌋₊ = T := Nat.floor_natCast T
  have hfl3 : ⌊13 * (T : ℝ)⌋₊ = 13 * T := by
    rw [show (13 : ℝ) * T = ((13 * T : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_natCast _
  have hsub : ((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ a < p ∧ p ∣ 6 * t + 5) ⊆
      (P1.biUnion fun p => (Icc T (2 * T)).filter fun t => p ∣ 6 * t + 5) ∪
      (P2.biUnion fun p => (Icc T (2 * T)).filter fun t => p ∣ 6 * t + 5) := by
    intro t ht
    simp only [mem_filter, mem_Icc] at ht
    obtain ⟨⟨htT, ht2⟩, p, hp, hap, hpd⟩ := ht
    have hple : p ≤ 6 * t + 5 := Nat.le_of_dvd (by omega) hpd
    have hfa : ⌊a⌋₊ < p := (Nat.floor_lt ha0).2 hap
    simp only [mem_union, mem_biUnion, mem_filter, mem_Ioc, mem_Icc, hP1, hP2, hfl1, hfl2, hfl3]
    by_cases hpT : p ≤ T
    · exact Or.inl ⟨p, ⟨⟨hfa, hpT⟩, hp⟩, ⟨htT, ht2⟩, hpd⟩
    · exact Or.inr ⟨p, ⟨⟨by omega, by omega⟩, hp⟩, ⟨htT, ht2⟩, hpd⟩
  have hcard : ((((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ a < p ∧ p ∣ 6 * t + 5).card : ℕ) : ℝ) ≤
      sumPrimesIoc a ((T : ℝ) ^ (1 : ℝ)) (fun p => ((T / p + 1 : ℕ) : ℝ)) +
      sumPrimesIoc (T : ℝ) (13 * (T : ℝ)) (fun p => ((T / p + 1 : ℕ) : ℝ)) := by
    have hn : ((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ a < p ∧ p ∣ 6 * t + 5).card ≤
        (P1.biUnion fun p => (Icc T (2 * T)).filter fun t => p ∣ 6 * t + 5).card +
        (P2.biUnion fun p => (Icc T (2 * T)).filter fun t => p ∣ 6 * t + 5).card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hb1 : ((P1.biUnion fun p => (Icc T (2 * T)).filter fun t => p ∣ 6 * t + 5).card : ℝ) ≤
        sumPrimesIoc a ((T : ℝ) ^ (1 : ℝ)) (fun p => ((T / p + 1 : ℕ) : ℝ)) := by
      refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
      push_cast
      refine Finset.sum_le_sum fun p hp => ?_
      have := hdiv p (mem_filter.1 hp).2
      push_cast at this ⊢
      exact this
    have hb2 : ((P2.biUnion fun p => (Icc T (2 * T)).filter fun t => p ∣ 6 * t + 5).card : ℝ) ≤
        sumPrimesIoc (T : ℝ) (13 * (T : ℝ)) (fun p => ((T / p + 1 : ℕ) : ℝ)) := by
      refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
      push_cast
      refine Finset.sum_le_sum fun p hp => ?_
      have := hdiv p (mem_filter.1 hp).2
      push_cast at this ⊢
      exact this
    have := (Nat.cast_le (α := ℝ)).2 hn
    push_cast at this
    linarith
  refine hcard.trans ?_
  nlinarith

end Proofs.Erdos727

end
