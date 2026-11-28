module

public import problems.erdos_0727.lean.k3.cofactor
public import problems.erdos_0727.lean.quadratic.third_digit
public import problems.erdos_0727.lean.analytic.prime_recip_mod
public import problems.erdos_0727.lean.analytic.prime_sums
public import problems.erdos_0727.lean.quadratic.fixed_primes
public import problems.erdos_0727.lean.kummer

/-!
# Erdős #727, k = 3: primes above `√T`

With `t ∈ [T, 2T]`; every form `a t + b` is at most `422 T`.

* `large_primes_good_shift`: a prime `p > T^(1/2+η)` dividing a form `a t + b` with
  `p mod a` not a bad class gives `p² ∣ C(2n, n)` (via `sq_dvd_of_large`).
* `noCarryThree`, `cardBadPrime`: for a form `a t + b`, a prime `43 ≤ p ≤ T^(2/3−η)` with
  `p ∣ a t + b` fails only on a set of `t` with density about `1/2` in the class of `t` mod `p`.
* `card_bad_middle_le`: for a bad form, the `t` failing at a prime `p ∈ (T^(1/2+η), T^(2/3−η)]`
  in a bad class number at most `(card/φ · ½ log((2/3−η)/(1/2+η)) + ε) T`.
* `card_bad_top_le`: the `t` with a prime `p > T^(2/3−η)` in a bad class dividing the form
  number at most `(card/φ · log(1/(2/3−η)) + ε) T`.
-/

@[expose] public section

namespace Erdos727.K3

open Finset Filter Real

theorem form_bounds {a b : ℕ} (hab : (a, b) ∈ forms) : 0 < a ∧ a ≤ 210 ∧ 0 < b ∧ b ≤ 181 := by
  rw [mem_forms] at hab
  omega

theorem badForms_subset {ab : ℕ × ℕ} (h : ab ∈ badForms) : ab ∈ forms := by
  revert ab; decide

theorem large_primes_good_shift {η : ℝ} (hη : 0 < η) :
    ∀ᶠ T : ℕ in atTop, ∀ t ∈ Icc T (2 * T), ∀ p : ℕ, p.Prime → (T : ℝ) ^ (1 / 2 + η) < p →
      ∀ ab ∈ forms, p ∣ ab.1 * t + ab.2 → p % ab.1 ∉ badRes ab → p ^ 2 ∣ (2 * F t).choose (F t) := by
  have h2η : 0 < 2 * η := by linarith
  have hev := ((tendsto_rpow_atTop h2η).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    70000
  filter_upwards [hev, eventually_ge_atTop 100] with T hT hT1 t ht p hp hpT ab hab hdvd hr
  simp only [Function.comp] at hT
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hsq : ((T : ℝ) ^ (1 / 2 + η)) ^ 2 < (p : ℝ) ^ 2 :=
    pow_lt_pow_left₀ hpT (Real.rpow_nonneg hT0 _) (by norm_num)
  have hTT : ((T : ℝ) ^ (1 / 2 + η)) ^ 2 = T * (T : ℝ) ^ (2 * η) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hT0]
    have : (1 / 2 + η) * ((2 : ℕ) : ℝ) = 1 + 2 * η := by push_cast; ring
    rw [this, Real.rpow_add' hT0 (by linarith), Real.rpow_one]
  have hpN : 70000 * T < p ^ 2 := by
    have hlt : (70000 : ℝ) * T < (p : ℝ) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hT hT0
      linarith
    exact_mod_cast hlt
  have hmem := Finset.mem_Icc.1 ht
  obtain ⟨a, b⟩ := ab
  obtain ⟨ha0, ha1, hb0, hb1⟩ := form_bounds hab
  obtain ⟨c, hc⟩ := hdvd
  dsimp only at hc hr ⊢
  have hc' : a * t + b = c * p := by rw [hc, mul_comm]
  have hcp : c * p ≤ 422 * T := by
    have : a * t ≤ 210 * (2 * T) := Nat.mul_le_mul ha1 hmem.2
    omega
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · subst h; simp at hc'; omega
    · exact h
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h; simp at hpN
    · exact h
  have hbig1 : 70000 * c < 422 * p := by
    have h1 : p * (70000 * c) < p * (422 * p) := by
      have : 70000 * (c * p) ≤ 70000 * (422 * T) := Nat.mul_le_mul_left _ hcp
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left h1
  have hp844 : 844 ≤ p := by
    by_contra h
    have : p ≤ 843 := by omega
    nlinarith
  refine sq_dvd_of_large hab hp hcpos hc' ?_ hr
  omega

theorem carry_one_of_dvd_add_j {n p j : ℕ} (hj0 : 0 < j) (hj : 2 * j ≤ p) (h : p ∣ n + j) :
    p ≤ 2 * (n % p) := by
  have : n % p = p - j := by
    obtain ⟨c, hc⟩ := h
    have : n % p < p := Nat.mod_lt _ (by omega)
    have h3 : (n % p + j) % p = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hc, Nat.mul_mod_right]
    rcases Nat.lt_or_ge (n % p + j) p with h4 | h4
    · rw [Nat.mod_eq_of_lt h4] at h3; omega
    · rw [Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)] at h3; omega
  omega

theorem exists_carry_of_form {p a b t : ℕ} (hp : p.Prime) (h43 : 43 ≤ p) (hab : (a, b) ∈ forms)
    (hd : p ∣ a * t + b) : p ≤ 2 * (F t % p) := by
  have h := dvd_prod_of_form hab hd
  simp only [hp.dvd_mul] at h
  rcases h with ((h | h) | h) <;> [skip; skip; skip]
  · exact carry_one_of_dvd_add_j (j := 1) (by norm_num) (by omega) h
  · exact carry_one_of_dvd_add_j (j := 2) (by norm_num) (by omega) h
  · exact carry_one_of_dvd_add_j (j := 3) (by norm_num) (by omega) h

theorem noCarryThree {T p t a b : ℕ} (hab : (a, b) ∈ forms) (hp : p.Prime) (h43 : 43 ≤ p)
    (hp3 : p ^ 3 ≤ T ^ 2) (ht : T ≤ t) (hd : p ∣ a * t + b)
    (hv : ((2 * F t).choose (F t)).factorization p < 2) : 2 * (F t % p ^ 3) < p ^ 3 := by
  by_contra hc
  push Not at hc
  have c1 : p ≤ 2 * (F t % p) := exists_carry_of_form hp h43 hab hd
  have hFt : t ^ 2 ≤ F t := by unfold F; nlinarith
  have hj : p ^ 3 ≤ 2 * F t := by
    have : T ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left ht 2
    omega
  have h2 := two_le_factorization_choose hp (le_refl 1) (by norm_num : 1 < 3) hj
    (by simpa using c1) hc
  have hC : (2 * F t).choose (F t) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have := (hp.pow_dvd_iff_le_factorization hC).1 h2
  omega

theorem cardBadPrime {T p a b : ℕ} (hab : (a, b) ∈ forms) (hp : p.Prime) (h43 : 43 ≤ p)
    (hpT : p ≤ T) (hp3 : p ^ 3 ≤ T ^ 2) {ε₁ : ℝ} (hε₁ : 0 < ε₁)
    (hno : ∀ t₀ S L : ℕ, (T : ℝ) / (2 * p) ≤ L →
      (((Ico S (S + L)).filter fun s => 2 * (F (t₀ + p * s) % p ^ 3) < p ^ 3).card : ℝ)
        ≤ (1 / 2 + ε₁) * L) :
    ((((Icc T (2 * T)).filter fun t =>
      p ∣ a * t + b ∧ ((2 * F t).choose (F t)).factorization p < 2).card : ℕ) : ℝ) ≤
      (1 / 2 + ε₁) * ((T / p + 1 : ℕ) : ℝ) := by
  have hppos : 0 < p := hp.pos
  have hL0 : (0 : ℝ) ≤ (1 / 2 + ε₁) * ((T / p + 1 : ℕ) : ℝ) := by positivity
  by_cases hemp : ((Icc T (2 * T)).filter fun t =>
      p ∣ a * t + b ∧ ((2 * F t).choose (F t)).factorization p < 2) = ∅
  · rw [hemp]; simpa using hL0
  obtain ⟨t₁, ht₁⟩ := Finset.nonempty_iff_ne_empty.2 hemp
  simp only [mem_filter, mem_Icc] at ht₁
  set t₀ := t₁ % p with ht₀
  have ht₀p : t₀ < p := Nat.mod_lt _ hppos
  set S := (T - t₀ + p - 1) / p with hS
  set L := T / p + 1 with hLdef
  have hcop : Nat.Coprime p a :=
    (Nat.Prime.coprime_iff_not_dvd hp).2 (not_dvd_leading hp h43 hab)
  have hSa : T - t₀ ≤ p * S := by
    have h1 : p * S + (T - t₀ + p - 1) % p = T - t₀ + p - 1 := Nat.div_add_mod _ _
    have h2 := Nat.mod_lt (T - t₀ + p - 1) hppos
    omega
  have hTp := Nat.div_add_mod T p
  have hTp' := Nat.mod_lt T hppos
  have hmem : ∀ t : ℕ, t ∈ ((Icc T (2 * T)).filter fun t =>
      p ∣ a * t + b ∧ ((2 * F t).choose (F t)).factorization p < 2) →
      t₀ + p * (t / p) = t ∧ t / p ∈ Ico S (S + L) ∧
        2 * (F (t₀ + p * (t / p)) % p ^ 3) < p ^ 3 := by
    intro t ht
    simp only [mem_filter, mem_Icc] at ht
    obtain ⟨⟨htT, ht2⟩, hd, hv⟩ := ht
    have hmod : t % p = t₀ := by
      have h1 : a * t + b ≡ a * t₁ + b [MOD p] :=
        ((Nat.modEq_zero_iff_dvd.2 hd).trans (Nat.modEq_zero_iff_dvd.2 ht₁.2.1).symm)
      have h2 : a * t ≡ a * t₁ [MOD p] := Nat.ModEq.add_right_cancel' b h1
      exact Nat.ModEq.cancel_left_of_coprime (by simpa [Nat.gcd_comm] using hcop) h2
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
      exact noCarryThree hab hp h43 hp3 htT hd hv
  have hsub : ((Icc T (2 * T)).filter fun t =>
      p ∣ a * t + b ∧ ((2 * F t).choose (F t)).factorization p < 2) ⊆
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
theorem card_bad_middle_le {a b : ℕ} (hab : (a, b) ∈ badForms) {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) (hη' : η < 1 / 12) :
    ∀ᶠ T : ℕ in atTop, (((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ (T : ℝ) ^ (1 / 2 + η) < p ∧ (p : ℝ) ≤ (T : ℝ) ^ (2 / 3 - η) ∧
        p % a ∈ badRes (a, b) ∧ p ∣ a * t + b ∧
        ((2 * F t).choose (F t)).factorization p < 2).card : ℝ)
      ≤ ((badRes (a, b)).card / Nat.totient a * (1 / 2 * log ((2 / 3 - η) / (1 / 2 + η))) + ε)
        * T := by
  have hf : (a, b) ∈ forms := badForms_subset hab
  obtain ⟨ha0, -, -, -⟩ := form_bounds hf
  have : NeZero a := ⟨ha0.ne'⟩
  have hR : ∀ r ∈ badRes (a, b), r.Coprime a ∧ r < a := fun r hr => badRes_coprime (a, b) hf r hr
  have hα : 0 < 1 / 2 + η := by linarith
  have hαβ : 1 / 2 + η < 2 / 3 - η := by linarith
  have hβ : 2 / 3 - η ≤ 1 := by linarith
  set Λ : ℝ := log ((2 / 3 - η) / (1 / 2 + η)) with hΛ
  have hΛ0 : 0 ≤ Λ := by
    refine Real.log_nonneg ?_
    rw [le_div_iff₀ hα]; linarith
  set X : ℝ := ((badRes (a, b)).card : ℝ) * Λ / (Nat.totient a : ℝ) with hX
  have hX0 : 0 ≤ X := by positivity
  set Y : ℝ := X + ε / 3 with hY
  have hY0 : 0 ≤ Y := by positivity
  set ε₁ : ℝ := min 1 (ε / (2 * (Y + 1))) with hε₁
  have hε₁pos : 0 < ε₁ := lt_min one_pos (by positivity)
  have hε₁1 : ε₁ ≤ 1 := min_le_left _ _
  have hε₁2 : ε₁ * (Y + 1) ≤ ε / 2 := by
    calc ε₁ * (Y + 1) ≤ ε / (2 * (Y + 1)) * (Y + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ε / 2 := by field_simp
  obtain ⟨T₀, hT₀⟩ := card_no_carry_three_le_quad 210 391 179 (by norm_num) hε₁pos hη
  have hcomb : (1 / 2 + ε₁) * Y ≤ (badRes (a, b)).card / Nat.totient a * (1 / 2 * Λ) + ε := by
    have e : ((badRes (a, b)).card : ℝ) / Nat.totient a * (1 / 2 * Λ) = X / 2 := by
      rw [hX]; ring
    rw [e]
    nlinarith
  filter_upwards [sum_primes_Ioc_rpow_mod_le (q := a) (badRes (a, b)) hR (α := 1 / 2 + η)
      (β := 2 / 3 - η) (ε := ε / 3) hα hαβ hβ (by linarith),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop 43,
    eventually_ge_atTop ⌈T₀⌉₊, eventually_ge_atTop 1] with T h1 h7 hT hT1
  simp only [Function.comp] at h7
  have hT1' : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hTT₀ : T₀ ≤ T := (Nat.le_ceil T₀).trans (by exact_mod_cast hT)
  set lo : ℝ := (T : ℝ) ^ (1 / 2 + η) with hlo
  set hi : ℝ := (T : ℝ) ^ (2 / 3 - η) with hhi
  have hlo0 : 0 ≤ lo := Real.rpow_nonneg hT0 _
  have hhi0 : 0 ≤ hi := Real.rpow_nonneg hT0 _
  have hloT : (T : ℝ) ^ (1 / 2 : ℝ) ≤ lo :=
    Real.rpow_le_rpow_of_exponent_le hT1' (by linarith)
  set P := (Ioc ⌊lo⌋₊ ⌊hi⌋₊).filter (fun p => p.Prime ∧ p % a ∈ badRes (a, b)) with hP
  have hsub : ((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ lo < p ∧ (p : ℝ) ≤ hi ∧ p % a ∈ badRes (a, b) ∧ p ∣ a * t + b ∧
        ((2 * F t).choose (F t)).factorization p < 2) ⊆
      P.biUnion fun p => (Icc T (2 * T)).filter fun t =>
        p ∣ a * t + b ∧ ((2 * F t).choose (F t)).factorization p < 2 := by
    intro t ht
    simp only [mem_filter] at ht
    obtain ⟨htI, p, hp, hap, hpb, hpr, hpd, hv⟩ := ht
    simp only [mem_biUnion, hP, mem_filter, mem_Ioc]
    exact ⟨p, ⟨⟨(Nat.floor_lt hlo0).2 hap, Nat.le_floor hpb⟩, hp, hpr⟩, htI, hpd, hv⟩
  have hper : ∀ p ∈ P, ((((Icc T (2 * T)).filter fun t =>
        p ∣ a * t + b ∧ ((2 * F t).choose (F t)).factorization p < 2).card : ℕ) : ℝ) ≤
      (1 / 2 + ε₁) * ((T / p + 1 : ℕ) : ℝ) := by
    intro p hpP
    simp only [hP, mem_filter, mem_Ioc] at hpP
    obtain ⟨⟨hlo', hhi'⟩, hp, -⟩ := hpP
    have hap : lo < p := lt_of_lt_of_le (Nat.lt_floor_add_one lo) (by exact_mod_cast hlo')
    have hpb : (p : ℝ) ≤ hi := (Nat.cast_le.2 hhi').trans (Nat.floor_le hhi0)
    have h43 : 43 ≤ p := by
      have : (43 : ℝ) < p := lt_of_le_of_lt (h7.trans hloT) hap
      exact_mod_cast this.le
    have hbT : hi ≤ T := by
      simpa using Real.rpow_le_rpow_of_exponent_le hT1' (by linarith : 2 / 3 - η ≤ 1)
    have hpT : p ≤ T := by exact_mod_cast hpb.trans hbT
    have hp3 : p ^ 3 ≤ T ^ 2 := by
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      have h3 : (p : ℝ) ^ 3 ≤ (T : ℝ) ^ 2 := by
        calc (p : ℝ) ^ 3 ≤ hi ^ 3 := pow_le_pow_left₀ hp0 hpb 3
          _ = (T : ℝ) ^ (2 - 3 * η) := by
              rw [hhi, ← Real.rpow_natCast, ← Real.rpow_mul hT0]
              congr 1
              push_cast
              ring
          _ ≤ (T : ℝ) ^ (2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hT1' (by linarith)
          _ = (T : ℝ) ^ 2 := by norm_cast
      exact_mod_cast h3
    refine cardBadPrime hf hp h43 hpT hp3 hε₁pos ?_
    intro t₀ S L hL
    have := hT₀ T hTT₀ p hp (hloT.trans hap.le) hpb t₀ S L hL
    simpa only [F_eq_quad] using this
  have hcard : ((((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ lo < p ∧ (p : ℝ) ≤ hi ∧ p % a ∈ badRes (a, b) ∧ p ∣ a * t + b ∧
        ((2 * F t).choose (F t)).factorization p < 2).card : ℕ) : ℝ) ≤
      (1 / 2 + ε₁) * ∑ p ∈ P, ((T / p + 1 : ℕ) : ℝ) := by
    refine (Nat.cast_le.2 ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)).trans ?_
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => by
      have := hper p hp
      push_cast at this
      exact this
  refine hcard.trans ?_
  have h1' : ∑ p ∈ P, ((T / p + 1 : ℕ) : ℝ) ≤ Y * T := by
    have := h1
    simp only [hP]
    have e : ((badRes (a, b)).card : ℝ) * Real.log ((2 / 3 - η) / (1 / 2 + η)) /
        (Nat.totient a : ℝ) + ε / 3 = Y := by rw [hY, hX]
    rw [e] at this
    exact this
  calc _ ≤ (1 / 2 + ε₁) * (Y * T) :=
        mul_le_mul_of_nonneg_left h1' (by positivity)
    _ = ((1 / 2 + ε₁) * Y) * T := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcomb hT0

open Classical in
theorem card_bad_top_le {a b : ℕ} (hab : (a, b) ∈ badForms) {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) (hη' : η < 2 / 3) :
    ∀ᶠ T : ℕ in atTop, (((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ (T : ℝ) ^ (2 / 3 - η) < p ∧ p % a ∈ badRes (a, b) ∧
        p ∣ a * t + b).card : ℝ)
      ≤ ((badRes (a, b)).card / Nat.totient a * log (1 / (2 / 3 - η)) + ε) * T := by
  have hf : (a, b) ∈ forms := badForms_subset hab
  obtain ⟨ha0, ha1, hb0, hb1⟩ := form_bounds hf
  have : NeZero a := ⟨ha0.ne'⟩
  have hR : ∀ r ∈ badRes (a, b), r.Coprime a ∧ r < a := fun r hr => badRes_coprime (a, b) hf r hr
  have hα : 0 < 2 / 3 - η := by linarith
  filter_upwards [sum_primes_Ioc_rpow_mod_le (q := a) (badRes (a, b)) hR (α := 2 / 3 - η)
      (β := 1) (ε := ε / 2) hα (by linarith) le_rfl (by linarith),
    sum_primes_Ioc_linear_le (C := 422) (ε := ε / 2) (by norm_num) (by linarith),
    eventually_ge_atTop 211,
    ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 211]
    with T h1 h2 hT5 hT211
  simp only [Function.comp] at hT211
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hdiv : ∀ p : ℕ, p.Prime → 210 < p →
      (((Icc T (2 * T)).filter fun t => p ∣ a * t + b).card : ℝ) ≤ ((T / p + 1 : ℕ) : ℝ) := by
    intro p hp hp210
    have := card_dvd_linear_le hp 0 T a b (fun h _ => by
      have := Nat.le_of_dvd ha0 h
      omega)
    simp only [zero_add, pow_one] at this
    exact_mod_cast this
  set lo : ℝ := (T : ℝ) ^ (2 / 3 - η) with hlo
  have hlo0 : 0 ≤ lo := Real.rpow_nonneg hT0 _
  set P1 := (Ioc ⌊lo⌋₊ ⌊(T : ℝ) ^ (1 : ℝ)⌋₊).filter
    (fun p => p.Prime ∧ p % a ∈ badRes (a, b)) with hP1
  set P2 := (Ioc ⌊(T : ℝ)⌋₊ ⌊422 * (T : ℝ)⌋₊).filter Nat.Prime with hP2
  have hfl1 : ⌊(T : ℝ) ^ (1 : ℝ)⌋₊ = T := by simp
  have hfl2 : ⌊(T : ℝ)⌋₊ = T := Nat.floor_natCast T
  have hfl3 : ⌊422 * (T : ℝ)⌋₊ = 422 * T := by
    rw [show (422 : ℝ) * T = ((422 * T : ℕ) : ℝ) by push_cast; ring]
    exact Nat.floor_natCast _
  have hsub : ((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ lo < p ∧ p % a ∈ badRes (a, b) ∧ p ∣ a * t + b) ⊆
      (P1.biUnion fun p => (Icc T (2 * T)).filter fun t => p ∣ a * t + b) ∪
      (P2.biUnion fun p => (Icc T (2 * T)).filter fun t => p ∣ a * t + b) := by
    intro t ht
    simp only [mem_filter, mem_Icc] at ht
    obtain ⟨⟨htT, ht2⟩, p, hp, hap, hpr, hpd⟩ := ht
    have hat : a * t ≤ 210 * (2 * T) := Nat.mul_le_mul ha1 ht2
    have hple : p ≤ a * t + b := Nat.le_of_dvd (by nlinarith) hpd
    have hfa : ⌊lo⌋₊ < p := (Nat.floor_lt hlo0).2 hap
    simp only [mem_union, mem_biUnion, mem_filter, mem_Ioc, mem_Icc, hP1, hP2, hfl1, hfl2, hfl3]
    by_cases hpT : p ≤ T
    · exact Or.inl ⟨p, ⟨⟨hfa, hpT⟩, hp, hpr⟩, ⟨htT, ht2⟩, hpd⟩
    · exact Or.inr ⟨p, ⟨⟨by omega, by omega⟩, hp⟩, ⟨htT, ht2⟩, hpd⟩
  have hp210 : ∀ p : ℕ, lo < p → 210 < p := fun p hp => by
    have : (210 : ℝ) < p := lt_of_le_of_lt (by rw [hlo]; linarith) hp
    exact_mod_cast this
  have hb1' : ((P1.biUnion fun p => (Icc T (2 * T)).filter fun t => p ∣ a * t + b).card : ℝ) ≤
      ∑ p ∈ P1, ((T / p + 1 : ℕ) : ℝ) := by
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    push_cast
    refine Finset.sum_le_sum fun p hp => ?_
    simp only [hP1, mem_filter, mem_Ioc] at hp
    have hap : lo < p := lt_of_lt_of_le (Nat.lt_floor_add_one lo) (by exact_mod_cast hp.1.1)
    have := hdiv p hp.2.1 (hp210 p hap)
    push_cast at this ⊢
    exact this
  have hb2' : ((P2.biUnion fun p => (Icc T (2 * T)).filter fun t => p ∣ a * t + b).card : ℝ) ≤
      sumPrimesIoc (T : ℝ) (422 * (T : ℝ)) (fun p => ((T / p + 1 : ℕ) : ℝ)) := by
    refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    push_cast
    refine Finset.sum_le_sum fun p hp => ?_
    have hp' := mem_filter.1 hp
    have hpT : T < p := by
      have := (mem_Ioc.1 hp'.1).1
      rwa [hfl2] at this
    have := hdiv p hp'.2 (by omega)
    push_cast at this ⊢
    exact this
  have hn : ((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ lo < p ∧ p % a ∈ badRes (a, b) ∧ p ∣ a * t + b).card ≤
      (P1.biUnion fun p => (Icc T (2 * T)).filter fun t => p ∣ a * t + b).card +
      (P2.biUnion fun p => (Icc T (2 * T)).filter fun t => p ∣ a * t + b).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hn' := (Nat.cast_le (α := ℝ)).2 hn
  push_cast at hn'
  have h1' : ∑ p ∈ P1, ((T / p + 1 : ℕ) : ℝ) ≤
      ((badRes (a, b)).card * log (1 / (2 / 3 - η)) / (Nat.totient a : ℝ) + ε / 2) * T := by
    simpa [hP1] using h1
  have e : ((badRes (a, b)).card : ℝ) / Nat.totient a * log (1 / (2 / 3 - η)) =
      (badRes (a, b)).card * log (1 / (2 / 3 - η)) / (Nat.totient a : ℝ) := by ring
  rw [e]
  nlinarith

end Erdos727.K3

end
