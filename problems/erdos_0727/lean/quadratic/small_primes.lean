module

public import problems.erdos_0727.lean.quadratic.basic
public import problems.erdos_0727.lean.analytic.prime_recip
public import problems.erdos_0727.lean.analytic.prime_sums
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Lemma 2 of the note: small growing primes

For `n = quad A B C t`, the `t ∈ [T, 2T]` that fail at some prime `p₀ ≤ p ≤ T^δ` number at
most `ε(δ)·T`, with `ε(δ) → 0`.

* `quad_mod_injective`: on a class `t ≡ t' (mod p)` with `p ∤ 2At + B`, `quad A B C` is
  injective modulo `p^L`, because `quad t − quad t' = (t − t')(A(t + t') + B)` and the second
  factor is `≡ 2At + B (mod p)`.
* `card_no_carry_class_le`: in a fixed class modulo `p`, there are at most
  `((p+1)/2)^(L−1)` residues `r mod p^L` with no carry at positions `2, …, L`.
* `card_class_le_quad`: the count of `t ∈ [T, 2T]` in a class modulo `p` with no carry at
  positions `2, …, L`.
* `sum_inv_primes_Ioc_sq_le`: `Σ_{y < p ≤ y²} 1/p` is bounded uniformly in `y`
  (from equation (26)).
* `small_primes_bad_of`: Lemma 2 for an arbitrary family of bad events `Bad p t`, whose
  count for each prime `p ≥ p₀` is bounded by `c (T + 1) (4/7)^M / p`.
-/

@[expose] public section

namespace Erdos727

open Finset Filter

theorem quad_modEq {A B C x y m : ℕ} (h : x ≡ y [MOD m]) :
    quad A B C x ≡ quad A B C y [MOD m] := by
  unfold quad
  exact (((h.pow 2).mul_left A).add (h.mul_left B)).add_right C

theorem quad_mod_injective {A B C p : ℕ} (hp : p.Prime) {t t' L : ℕ} (htt' : t % p = t' % p)
    (hu : ¬ p ∣ 2 * A * t + B) (hF : quad A B C t % p ^ L = quad A B C t' % p ^ L) :
    t % p ^ L = t' % p ^ L := by
  have hm : ¬ p ∣ A * (t + t') + B := by
    intro h
    apply hu
    have h3 : A * t' ≡ A * t [MOD p] := Nat.ModEq.mul_left A htt'.symm
    have h2 : A * (t + t') + B ≡ 2 * A * t + B [MOD p] := by
      have := ((Nat.ModEq.refl (A * t)).add h3).add (Nat.ModEq.refl B)
      rw [show A * t + A * t = 2 * A * t by ring] at this
      rwa [show A * (t + t') + B = A * t + A * t' + B by ring]
    exact (h2.dvd_iff dvd_rfl).1 h
  have hcop : Nat.Coprime (p ^ L) (A * (t + t') + B) :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  have hd : ((p ^ L : ℕ) : ℤ) ∣ (t' : ℤ) - t := by
    have h1 : ((p ^ L : ℕ) : ℤ) ∣ (quad A B C t' : ℤ) - quad A B C t := (Nat.modEq_iff_dvd.1 hF)
    have h2 : (quad A B C t' : ℤ) - quad A B C t =
        ((t' : ℤ) - t) * ((A * (t + t') + B : ℕ) : ℤ) := by
      rw [quad_sub]; push_cast; ring
    rw [h2] at h1
    have hc : IsCoprime ((p ^ L : ℕ) : ℤ) ((A * (t + t') + B : ℕ) : ℤ) :=
      Nat.isCoprime_iff_coprime.2 hcop
    exact hc.dvd_of_dvd_mul_right h1
  exact Nat.modEq_iff_dvd.2 hd

open Classical in
theorem card_no_carry_class_le (p L a : ℕ) (hp : 2 ≤ p) :
    ((range (p ^ L)).filter fun r =>
        r % p = a ∧ ∀ i ∈ Icc 2 L, 2 * (r % p ^ i) < p ^ i).card ≤ ((p + 1) / 2) ^ (L - 1) := by
  induction L with
  | zero => 
    refine le_trans (Finset.card_le_one.2 ?_) (by simp)
    intro x hx y hy
    simp only [mem_filter, mem_range, pow_zero] at hx hy
    omega
  | succ L ih =>
    by_cases hL : L = 0
    · subst hL
      simp only [zero_add, pow_one, Nat.sub_self, pow_zero]
      refine Finset.card_le_one.2 fun x hx y hy => ?_
      simp only [mem_filter, mem_range] at hx hy
      rw [Nat.mod_eq_of_lt hx.1] at hx
      rw [Nat.mod_eq_of_lt hy.1] at hy
      omega
    · have hL1 : 1 ≤ L := Nat.pos_of_ne_zero hL
      have hpL : 0 < p ^ L := pow_pos (by omega) _
      have hsub : ((range (p ^ (L + 1))).filter fun r =>
          r % p = a ∧ ∀ i ∈ Icc 2 (L + 1), 2 * (r % p ^ i) < p ^ i).card ≤
          (((range (p ^ L)).filter fun r =>
            r % p = a ∧ ∀ i ∈ Icc 2 L, 2 * (r % p ^ i) < p ^ i) ×ˢ
            range ((p + 1) / 2)).card := by
        refine Finset.card_le_card_of_injOn (fun r => (r % p ^ L, r / p ^ L)) ?_ ?_
        · intro r hr
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hr
          obtain ⟨hr1, hr2, hr3⟩ := hr
          simp only [coe_product, coe_filter, mem_range, Set.mem_prod, Set.mem_ofPred_eq]
          have hdiv : r / p ^ L < p := by
            rw [Nat.div_lt_iff_lt_mul hpL]; rw [pow_succ] at hr1; linarith
          have hlast := hr3 (L + 1) (by simp [mem_Icc]; omega)
          rw [Nat.mod_eq_of_lt hr1] at hlast
          have hdecomp := Nat.mod_add_div r (p ^ L)
          have hpow : p ^ (L + 1) = p ^ L * p := pow_succ _ _
          rw [hpow] at hlast
          have h2d : 2 * (r / p ^ L) < p := by
            by_contra hc
            push Not at hc
            have : p ^ L * p ≤ p ^ L * (2 * (r / p ^ L)) := Nat.mul_le_mul_left _ hc
            have := Nat.zero_le (r % p ^ L)
            nlinarith
          refine ⟨⟨Nat.mod_lt _ hpL, ?_, ?_⟩, ?_⟩
          · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p hL)]; exact hr2
          · intro i hi
            rw [mem_Icc] at hi
            rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hi.2)]
            exact hr3 i (by rw [mem_Icc]; omega)
          · rw [mem_coe, mem_range]; omega
        · intro r hr r' hr' h
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hr hr'
          simp only [Prod.mk.injEq] at h
          rw [← Nat.mod_add_div r (p ^ L), ← Nat.mod_add_div r' (p ^ L), h.1, h.2]
      refine hsub.trans ?_
      rw [card_product, card_range]
      have := ih
      calc _ ≤ ((p + 1) / 2) ^ (L - 1) * ((p + 1) / 2) := Nat.mul_le_mul this le_rfl
        _ = ((p + 1) / 2) ^ (L + 1 - 1) := by
          rw [← pow_succ]; congr 1; omega

theorem sum_inv_primes_Ioc_sq_le :
    ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y → primeRecipSum (y ^ 2) - primeRecipSum y ≤ C := by
  have hlim := tendsto_primeRecipSum_rpow' (α := 1) (β := 2) one_pos (by norm_num)
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds
    (show Real.log (2 / 1) < Real.log (2 / 1) + 1 by linarith)))
  refine ⟨max (Real.log (2 / 1) + 1) (primeRecipSum ((max x₀ 2) ^ 2)), fun y hy => ?_⟩
  by_cases hyx : max x₀ 2 ≤ y
  · refine (le_max_left _ _).trans' ?_
    have := hx₀ y ((le_max_left _ _).trans hyx)
    rw [Real.rpow_two, Real.rpow_one] at this
    exact this.le
  · push Not at hyx
    refine (le_max_right _ _).trans' ?_
    have := primeRecipSum_mono (x := y ^ 2) (y := (max x₀ 2) ^ 2) (by positivity)
      (by have : y ≤ max x₀ 2 := hyx.le; nlinarith)
    linarith [primeRecipSum_nonneg y]

theorem card_Icc_modEq_le (T m s : ℕ) (hm : 0 < m) :
    ((Icc T (2 * T)).filter fun t => t % m = s).card ≤ T / m + 2 := by
  have h1 : ((Icc T (2 * T)).filter fun t => t % m = s).card ≤ (Icc (T / m) (2 * T / m)).card := by
    refine Finset.card_le_card_of_injOn (fun t => t / m) ?_ ?_
    · intro t ht
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ht
      simp only [coe_Icc, Set.mem_Icc]
      exact ⟨Nat.div_le_div_right ht.1.1, Nat.div_le_div_right ht.1.2⟩
    · intro t ht t' ht' h
      simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at ht ht'
      rw [← Nat.mod_add_div t m, ← Nat.mod_add_div t' m, ht.2]
      simp only at h
      rw [h, ht'.2]
  rw [Nat.card_Icc] at h1
  have h2 : 2 * T / m < 2 * (T / m) + 2 := by
    rw [Nat.div_lt_iff_lt_mul hm]
    have := Nat.mod_add_div T m
    have := Nat.mod_lt T hm
    nlinarith
  omega

theorem card_root_le_one {p c d : ℕ} (hp : p.Prime) (hc : ¬ p ∣ c) :
    ((range p).filter fun a => p ∣ c * a + d).card ≤ 1 := by
  refine Finset.card_le_one.2 fun x hx y hy => ?_
  simp only [mem_filter, mem_range] at hx hy
  have h1 : c * x + d ≡ c * y + d [MOD p] :=
    (Nat.modEq_zero_iff_dvd.2 hx.2).trans (Nat.modEq_zero_iff_dvd.2 hy.2).symm
  have h2 : x ≡ y [MOD p] := Nat.ModEq.cancel_left_of_coprime
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hc) (Nat.ModEq.add_right_cancel' d h1)
  unfold Nat.ModEq at h2
  rwa [Nat.mod_eq_of_lt hx.1, Nat.mod_eq_of_lt hy.1] at h2

open Classical in
theorem card_class_le_quad {A B C p T L a : ℕ} (hp : p.Prime) (hL : 1 ≤ L) (ha : a < p)
    (hu : ¬ p ∣ 2 * A * a + B) :
    ((Icc T (2 * T)).filter fun t =>
      t % p = a ∧ ∀ i ∈ Icc 2 L, 2 * (quad A B C t % p ^ i) < p ^ i).card ≤
      ((p + 1) / 2) ^ (L - 1) * (T / p ^ L + 2) := by
  have hpL : 0 < p ^ L := pow_pos hp.pos _
  have hpd : p ∣ p ^ L := dvd_pow_self p (by omega)
  have hap : a % p = a := Nat.mod_eq_of_lt ha
  set S := (range (p ^ L)).filter fun s =>
    s % p = a ∧ ∀ i ∈ Icc 2 L, 2 * (quad A B C s % p ^ i) < p ^ i with hS
  have hSc : S.card ≤ ((p + 1) / 2) ^ (L - 1) := by
    refine (Finset.card_le_card_of_injOn (fun s => quad A B C s % p ^ L) ?_ ?_).trans
      (card_no_carry_class_le p L (quad A B C a % p) hp.two_le)
    · intro s hs
      simp only [hS, coe_filter, mem_range, Set.mem_ofPred_eq] at hs ⊢
      obtain ⟨hs1, hs2, hs3⟩ := hs
      refine ⟨Nat.mod_lt _ hpL, ?_, ?_⟩
      · rw [Nat.mod_mod_of_dvd _ hpd]
        have : s ≡ a [MOD p] := by unfold Nat.ModEq; rw [hs2, hap]
        exact quad_modEq this
      · intro i hi
        rw [mem_Icc] at hi
        rw [Nat.mod_mod_of_dvd _ (pow_dvd_pow p hi.2)]
        exact hs3 i (by rw [mem_Icc]; exact hi)
    · intro s hs s' hs' h
      simp only [hS, coe_filter, mem_range, Set.mem_ofPred_eq] at hs hs'
      simp only at h
      have hss : s % p = s' % p := by rw [hs.2.1, hs'.2.1]
      have hu' : ¬ p ∣ 2 * A * s + B := by
        intro hd
        apply hu
        have : s ≡ a [MOD p] := by unfold Nat.ModEq; rw [hs.2.1, hap]
        exact ((((Nat.ModEq.refl (2 * A)).mul this).add (Nat.ModEq.refl B)).dvd_iff dvd_rfl).1 hd
      have := quad_mod_injective hp hss hu' h
      rwa [Nat.mod_eq_of_lt hs.1, Nat.mod_eq_of_lt hs'.1] at this
  have himg : ((Icc T (2 * T)).filter fun t =>
      t % p = a ∧ ∀ i ∈ Icc 2 L, 2 * (quad A B C t % p ^ i) < p ^ i).image
        (fun t => t % p ^ L) ⊆ S := by
    intro s hs
    simp only [mem_image, mem_filter] at hs
    obtain ⟨t, ⟨_, ht2, ht3⟩, rfl⟩ := hs
    simp only [hS, mem_filter, mem_range]
    refine ⟨Nat.mod_lt _ hpL, ?_, ?_⟩
    · rw [Nat.mod_mod_of_dvd _ hpd, ht2]
    · intro i hi
      rw [mem_Icc] at hi
      have h1 : quad A B C (t % p ^ L) ≡ quad A B C t [MOD p ^ i] :=
        (quad_modEq (Nat.mod_modEq t (p ^ L))).of_dvd (pow_dvd_pow p hi.2)
      unfold Nat.ModEq at h1
      rw [h1]
      exact ht3 i (by rw [mem_Icc]; exact hi)
  calc _ ≤ (T / p ^ L + 2) * (Finset.image (fun t => t % p ^ L) ((Icc T (2 * T)).filter fun t =>
      t % p = a ∧ ∀ i ∈ Icc 2 L, 2 * (quad A B C t % p ^ i) < p ^ i)).card := by
        refine Finset.card_le_mul_card_image _ _ fun s _ => ?_
        refine le_trans (card_le_card ?_) (card_Icc_modEq_le T (p ^ L) s hpL)
        intro t ht
        simp only [mem_filter] at ht ⊢
        exact ⟨ht.1.1, ht.2⟩
    _ ≤ (T / p ^ L + 2) * ((p + 1) / 2) ^ (L - 1) :=
        Nat.mul_le_mul le_rfl ((card_le_card himg).trans hSc)
    _ = _ := mul_comm _ _

theorem exponent_block {p T L D k : ℕ} (hT : 2 ≤ T) (hD : 1 ≤ D)
    (hp : (p : ℝ) ≤ (T : ℝ) ^ ((1 / (D : ℝ)) / 2 ^ k)) (hTL : T < p ^ (L + 1)) :
    (k + 1) * D ≤ L := by
  have hT1 : (1 : ℝ) < T := by exact_mod_cast hT
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  set s : ℝ := (1 / (D : ℝ)) / 2 ^ k with hs
  have h1 : (p : ℝ) ^ (L + 1) ≤ ((T : ℝ) ^ s) ^ (L + 1) :=
    pow_le_pow_left₀ (by positivity) hp _
  have h2 : ((T : ℝ) ^ s) ^ (L + 1) = (T : ℝ) ^ (s * ((L + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have h3 : (T : ℝ) < (T : ℝ) ^ (s * ((L + 1 : ℕ) : ℝ)) := by
    calc (T : ℝ) < (p : ℝ) ^ (L + 1) := by exact_mod_cast hTL
      _ ≤ _ := h1.trans h2.le
  have h4 : (1 : ℝ) < s * ((L + 1 : ℕ) : ℝ) := by
    by_contra h
    push Not at h
    have := Real.rpow_le_rpow_of_exponent_le hT1.le h
    rw [Real.rpow_one] at this
    linarith
  have h5 : (D : ℝ) * 2 ^ k < ((L + 1 : ℕ) : ℝ) := by
    rw [hs, show 1 / (D : ℝ) / 2 ^ k * ((L + 1 : ℕ) : ℝ) = ((L + 1 : ℕ) : ℝ) / (D * 2 ^ k) by
      field_simp] at h4
    rwa [lt_div_iff₀ (by positivity), one_mul] at h4
  have h6 : D * 2 ^ k < L + 1 := by exact_mod_cast h5
  have h7 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
  nlinarith

theorem block_sum_le {C : ℝ} (hC : ∀ y : ℝ, 2 ≤ y → primeRecipSum (y ^ 2) - primeRecipSum y ≤ C)
    (hC0 : 0 ≤ C) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 7 ≤ p) {y : ℝ} (hy0 : 0 < y)
    (hblock : ∀ p ∈ P, y < p ∧ (p : ℝ) ≤ y ^ 2) : ∑ p ∈ P, (1 : ℝ) / p ≤ C := by
  rcases P.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
  · simpa using hC0
  have hy2 : 2 ≤ y := by
    have h7 : (7 : ℝ) ≤ p0 := by exact_mod_cast (hP p0 hp0).2
    have := (hblock p0 hp0).2
    by_contra h
    push Not at h
    nlinarith
  have hy1 : y ≤ y ^ 2 := by nlinarith
  have hsub : P ⊆ ((Iic ⌊y ^ 2⌋₊).filter Nat.Prime) \ ((Iic ⌊y⌋₊).filter Nat.Prime) := by
    intro p hp
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Iic]
    refine ⟨⟨Nat.le_floor (hblock p hp).2, (hP p hp).1⟩, fun h => ?_⟩
    have := Nat.floor_le hy0.le
    have := (hblock p hp).1
    have h' : (p : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast h.1
    linarith
  have hsub2 : (Iic ⌊y⌋₊).filter Nat.Prime ⊆ (Iic ⌊y ^ 2⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_Iic] at hp ⊢
    exact ⟨hp.1.trans (Nat.floor_le_floor hy1), hp.2⟩
  calc ∑ p ∈ P, (1 : ℝ) / p
      ≤ ∑ p ∈ ((Iic ⌊y ^ 2⌋₊).filter Nat.Prime) \ ((Iic ⌊y⌋₊).filter Nat.Prime), (1 : ℝ) / p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity
    _ = primeRecipSum (y ^ 2) - primeRecipSum y := by
        have := Finset.sum_sdiff (f := fun p : ℕ => (1 : ℝ) / p) hsub2
        unfold primeRecipSum
        linarith
    _ ≤ C := hC y hy2

theorem exists_block {a : ℕ → ℝ} {x : ℝ} (K : ℕ) (h0 : x ≤ a 0) (hK : a K < x) :
    ∃ k < K, a (k + 1) < x ∧ x ≤ a k := by
  induction K with
  | zero => exact absurd (h0.trans_lt hK) (lt_irrefl _)
  | succ K ih =>
    by_cases h : x ≤ a K
    · exact ⟨K, Nat.lt_succ_self K, hK, h⟩
    · push Not at h
      obtain ⟨k, hk, hk'⟩ := ih h
      exact ⟨k, by omega, hk'⟩

open Classical in
theorem small_primes_bad_of (Bad : ℕ → ℕ → Prop) [∀ p, DecidablePred (Bad p)] {p₀ : ℕ}
    (hp₀ : 7 ≤ p₀) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ p T M : ℕ, p.Prime → p₀ ≤ p → p ^ (M + 1) ≤ T →
      (((Icc T (2 * T)).filter (Bad p)).card : ℝ) ≤ c * ((T : ℝ) + 1) * (4 / 7) ^ M / p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℕ in atTop, (((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ p₀ ≤ p ∧ (p : ℝ) ≤ (T : ℝ) ^ δ ∧ Bad p t).card : ℝ) ≤ ε * T := by
  obtain ⟨C, hC⟩ := sum_inv_primes_Ioc_sq_le
  have hC'0 : 0 ≤ max C 0 := le_max_right _ _
  have hC' : ∀ y : ℝ, 2 ≤ y → primeRecipSum (y ^ 2) - primeRecipSum y ≤ max C 0 :=
    fun y hy => (hC y hy).trans (le_max_left _ _)
  set C' := max C 0 with hC'def
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one
    (show 0 < min (1 / 2) (ε / (7 * (c + 1) * (C' + 1))) by positivity)
    (show (4 / 7 : ℝ) < 1 by norm_num)
  set q : ℝ := (4 / 7 : ℝ) ^ D with hq
  have hq12 : q < 1 / 2 := lt_of_lt_of_le hD (min_le_left _ _)
  have hqε : q < ε / (7 * (c + 1) * (C' + 1)) := lt_of_lt_of_le hD (min_le_right _ _)
  have hq0 : 0 < q := by positivity
  have hD1 : 1 ≤ D := by
    rcases Nat.eq_zero_or_pos D with h | h
    · exfalso
      rw [h, pow_zero] at hq
      linarith
    · exact h
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD1
  refine ⟨1 / (D : ℝ), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 2] with T hT
  have hT1 : (1 : ℝ) < T := by exact_mod_cast hT
  have hT0 : (0 : ℝ) < T := by linarith
  set w : ℕ → ℝ := fun k => (T : ℝ) ^ ((1 / (D : ℝ)) / 2 ^ k) with hw
  -- number of blocks
  obtain ⟨K, hK⟩ : ∃ K : ℕ, w K < 2 := by
    have h0 : Tendsto (fun K : ℕ => (1 / (D : ℝ)) / 2 ^ K) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have h1 : Tendsto (fun K : ℕ => (T : ℝ) ^ ((1 / (D : ℝ)) / 2 ^ K)) atTop (nhds 1) := by
      have := (Real.continuous_const_rpow (a := (T : ℝ)) hT0.ne').continuousAt.tendsto.comp h0
      rw [Real.rpow_zero] at this
      exact this
    exact (h1.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))).exists
  set P : Finset ℕ := (Icc p₀ ⌊(T : ℝ) ^ (1 / (D : ℝ))⌋₊).filter Nat.Prime with hPdef
  set B : ℕ → Finset ℕ := fun p => (Icc T (2 * T)).filter (Bad p) with hB
  have hsub : ((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ p₀ ≤ p ∧ (p : ℝ) ≤ (T : ℝ) ^ (1 / (D : ℝ)) ∧ Bad p t) ⊆
      P.biUnion B := by
    intro t ht
    simp only [mem_filter] at ht
    obtain ⟨htI, p, hp, hp7, hpT, hb'⟩ := ht
    simp only [mem_biUnion, hPdef, hB, mem_filter, mem_Icc]
    exact ⟨p, ⟨⟨hp7, Nat.le_floor hpT⟩, hp⟩, by simpa [mem_Icc] using htI, hb'⟩
  -- per-prime bound
  have hterm : ∀ p ∈ P, ∃ k < K, (w (k + 1) < p ∧ (p : ℝ) ≤ w k) ∧
      ((B p).card : ℝ) ≤ 7 / 4 * c * ((T : ℝ) + 1) * q ^ (k + 1) / p := by
    intro p hpP
    simp only [hPdef, mem_filter, mem_Icc] at hpP
    obtain ⟨⟨hp7, hpf⟩, hp⟩ := hpP
    have hp7' : (7 : ℝ) ≤ p := by
      have : 7 ≤ p := hp₀.trans hp7
      exact_mod_cast this
    have hpT : (p : ℝ) ≤ w 0 := by
      have := Nat.floor_le (show 0 ≤ (T : ℝ) ^ (1 / (D : ℝ)) by positivity)
      have h' : (p : ℝ) ≤ ⌊(T : ℝ) ^ (1 / (D : ℝ))⌋₊ := by exact_mod_cast hpf
      simp only [hw, pow_zero, div_one]
      linarith
    obtain ⟨k, hk, hk1, hk2⟩ := exists_block K hpT (by linarith)
    have hpT' : p ≤ T := by
      have h1 : (T : ℝ) ^ (1 / (D : ℝ)) ≤ T := by
        have := Real.rpow_le_rpow_of_exponent_le hT1.le
          (show 1 / (D : ℝ) ≤ 1 by rw [div_le_one hD0]; exact_mod_cast hD1)
        simpa using this
      have : (p : ℝ) ≤ T := hpT.trans (by simpa [hw] using h1)
      exact_mod_cast this
    have hL1 : 1 ≤ Nat.log p T := Nat.log_pos hp.one_lt hpT'
    obtain ⟨M, hM⟩ : ∃ M, Nat.log p T = M + 1 := ⟨Nat.log p T - 1, by omega⟩
    have hpow : p ^ (M + 1) ≤ T := by
      rw [← hM]; exact Nat.pow_log_le_self p (by omega)
    have hlt : T < p ^ (Nat.log p T + 1) := Nat.lt_pow_succ_log_self hp.one_lt T
    have hexp := exponent_block (p := p) (T := T) (L := Nat.log p T) (D := D) (k := k) hT hD1
      hk2 hlt
    rw [hM] at hexp
    refine ⟨k, hk, ⟨hk1, hk2⟩, ?_⟩
    have h1 := hb p T M hp hp7 hpow
    have hp0 : (0 : ℝ) < p := by linarith
    have h2 : (4 / 7 : ℝ) ^ (M + 1) ≤ q ^ (k + 1) := by
      rw [hq, ← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
    have h3 : (4 / 7 : ℝ) ^ M ≤ 7 / 4 * q ^ (k + 1) := by
      have : (4 / 7 : ℝ) ^ (M + 1) = 4 / 7 * (4 / 7) ^ M := by ring
      rw [this] at h2
      linarith
    calc ((B p).card : ℝ) ≤ c * ((T : ℝ) + 1) * (4 / 7) ^ M / p := h1
      _ ≤ c * ((T : ℝ) + 1) * (7 / 4 * q ^ (k + 1)) / p := by gcongr
      _ = _ := by ring
  -- block sums
  have hblock : ∀ k : ℕ, ∑ p ∈ P.filter (fun p : ℕ => w (k + 1) < (p : ℝ) ∧ (p : ℝ) ≤ w k),
      (1 : ℝ) / p ≤ C' := by
    intro k
    refine block_sum_le hC' hC'0 _ (fun p hp => ?_) (y := w (k + 1)) (by positivity) ?_
    · simp only [hPdef, mem_filter, mem_Icc] at hp
      exact ⟨hp.1.2, hp₀.trans hp.1.1.1⟩
    · intro p hp
      simp only [mem_filter] at hp
      refine ⟨hp.2.1, ?_⟩
      have : w k = w (k + 1) ^ 2 := by
        simp only [hw]
        rw [← Real.rpow_natCast ((T : ℝ) ^ (1 / (D : ℝ) / 2 ^ (k + 1))) 2,
          ← Real.rpow_mul hT0.le]
        congr 1
        push_cast
        field_simp
        ring
      rw [← this]; exact hp.2.2
  -- geometric sum
  have hgeom : ∑ k ∈ range K, q ^ (k + 1) ≤ 2 * q := by
    have h1 : (1 - q) * ∑ k ∈ range K, q ^ k = 1 - q ^ K := mul_neg_geom_sum q K
    have h2 : 0 ≤ ∑ k ∈ range K, q ^ k := Finset.sum_nonneg fun k _ => by positivity
    have h3 : ∑ k ∈ range K, q ^ (k + 1) = q * ∑ k ∈ range K, q ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    have h4 : 0 ≤ q ^ K := by positivity
    rw [h3]
    nlinarith
  -- assemble
  calc (((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ p₀ ≤ p ∧ (p : ℝ) ≤ (T : ℝ) ^ (1 / (D : ℝ)) ∧ Bad p t).card : ℝ)
      ≤ ((P.biUnion B).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ p ∈ P, ((B p).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ p ∈ P, ∑ k ∈ range K,
          (if (w (k + 1) < p ∧ (p : ℝ) ≤ w k) then
            7 / 4 * c * ((T : ℝ) + 1) * q ^ (k + 1) / p else 0) := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨k, hk, hkb, hkc⟩ := hterm p hp
        refine hkc.trans ?_
        refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun k => if (w (k + 1) < p ∧
          (p : ℝ) ≤ w k) then 7 / 4 * c * ((T : ℝ) + 1) * q ^ (k + 1) / p else 0)
          (fun j _ => by positivity) (mem_range.2 hk))
        simp [hkb]
    _ = ∑ k ∈ range K, 7 / 4 * c * ((T : ℝ) + 1) * q ^ (k + 1) *
          ∑ p ∈ P.filter (fun p : ℕ => w (k + 1) < (p : ℝ) ∧ (p : ℝ) ≤ w k), (1 : ℝ) / p := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_filter (s := P) (p := fun p : ℕ => w (k + 1) < (p : ℝ) ∧ (p : ℝ) ≤ w k)
          (f := fun p => (1 : ℝ) / p), Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs <;> simp [div_eq_mul_inv]
    _ ≤ ∑ k ∈ range K, 7 / 4 * c * ((T : ℝ) + 1) * q ^ (k + 1) * C' :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hblock k) (by positivity)
    _ = 7 / 4 * c * ((T : ℝ) + 1) * C' * ∑ k ∈ range K, q ^ (k + 1) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 7 / 4 * c * ((T : ℝ) + 1) * C' * (2 * q) := by gcongr
    _ ≤ ε * T := by
        have h1 : q * (7 * (c + 1) * (C' + 1)) < ε :=
          (lt_div_iff₀ (by positivity : (0 : ℝ) < 7 * (c + 1) * (C' + 1))).1 hqε
        have hK0 : 0 ≤ c * C' * q := by positivity
        have h2 : 7 * (c * C' * q) ≤ q * (7 * (c + 1) * (C' + 1)) := by
          have : 0 ≤ c + C' + 1 := by linarith
          nlinarith [mul_nonneg hq0.le this]
        have h3 : 7 / 4 * c * ((T : ℝ) + 1) * C' * (2 * q) = 7 / 2 * (c * C' * q) * ((T : ℝ) + 1) := by
          ring
        rw [h3]
        nlinarith [mul_nonneg hK0 (by linarith : (0 : ℝ) ≤ 2 * T - (T + 1)),
          mul_nonneg hK0 hT0.le]

end Erdos727

end
