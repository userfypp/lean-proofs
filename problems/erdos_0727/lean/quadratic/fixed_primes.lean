module

public import problems.erdos_0727.lean.quadratic.basic
public import problems.erdos_0727.lean.fixed_primes

/-!
# Lemma 1 for general quadratic families: fixed primes

Generalization of `fixed_primes.lean` from `F = 6t² + 11t + 3` to `quad A B C` with
`2 ∣ A` and `B` coprime to `A` (and `0 < A` where the size of `quad` matters), and from `(n+1)(n+2)` to an arbitrary `Dv t` whose
`p`-adic valuation is large on few classes.

* `card_fiber_quad_le`: outside the class `p^H ∣ 2At + B`, the fibers of `quad mod p^L` have at
  most `2p^H` elements. If `p ∣ A` then `quad t − quad t' = (t − t')(A(t + t') + B)` and the
  second factor is a unit; otherwise `p` is odd and `4A·quad + B² = (2At + B)² + 4AC`.
* `card_R1_quad_le`, `bad_subset_quad`: the remaining counting steps.
* `fixed_prime_bad_density_quad`: Lemma 1.
* `fixed_prime_bad_density_of_quad`: the original `fixed_prime_bad_density`, as a special case.

For `k = 3` (`A = 210`, `B = 391`, `Dv = (F+1)(F+2)(F+3)`, `m = 6`) the hypotheses on `A`, `B`
hold: see `k3_quad_hypotheses`.
-/

@[expose] public section

namespace Erdos727

open Finset Filter Topology

theorem modEq_of_affine_quad {p M t t' c d : ℕ} (hc : Nat.Coprime p c)
    (h : c * t + d ≡ c * t' + d [MOD p ^ M]) : t ≡ t' [MOD p ^ M] := by
  have h1 : c * t ≡ c * t' [MOD p ^ M] := Nat.ModEq.add_right_cancel' d h
  exact Nat.ModEq.cancel_left_of_coprime (c := c) (hc.pow_left M) h1

theorem not_dvd_B_of_dvd_A {A B p : ℕ} (hBA : B.Coprime A) (hp : p.Prime) (hpA : p ∣ A) :
    ¬ p ∣ B := by
  intro hB
  have := Nat.dvd_gcd hB hpA
  rw [hBA.gcd_eq_one] at this
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)

theorem fiber_quad_dvd {A B C p : ℕ} (hBA : B.Coprime A) (hp : p.Prime) (hpA : p ∣ A) {L t t' : ℕ}
    (ht : t < p ^ L) (ht' : t' < p ^ L)
    (h : quad A B C t % p ^ L = quad A B C t' % p ^ L) : t = t' := by
  have hm : quad A B C t ≡ quad A B C t' [MOD p ^ L] := h
  have hd := (Nat.modEq_iff_dvd.1 hm)
  have hnd : ¬ p ∣ A * (t + t') + B := fun hd' =>
    not_dvd_B_of_dvd_A hBA hp hpA ((Nat.dvd_add_right (hpA.mul_right _)).1 hd')
  have hcop : IsCoprime ((p ^ L : ℕ) : ℤ) ((A * (t + t') + B : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).pow_left L)
  have hfac : ((quad A B C t' : ℤ) - quad A B C t) =
      ((t' : ℤ) - t) * ((A * (t + t') + B : ℕ) : ℤ) := by
    rw [quad_sub]; push_cast; ring
  rw [hfac] at hd
  have h2 := hcop.dvd_of_dvd_mul_right hd
  have h3 : ((t' : ℤ) - t) = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd h2
    rw [abs_lt]
    have : ((t : ℤ)) < ((p ^ L : ℕ) : ℤ) := by exact_mod_cast ht
    have : ((t' : ℤ)) < ((p ^ L : ℕ) : ℤ) := by exact_mod_cast ht'
    constructor <;> omega
  omega

theorem B_pos_of_coprime {A B : ℕ} (hA2 : 2 ∣ A) (hBA : B.Coprime A) : 0 < B := by
  rcases Nat.eq_zero_or_pos B with h | h
  · subst h
    rw [Nat.coprime_zero_left] at hBA
    subst hBA
    omega
  · exact h

theorem coprime_two_mul_of_not_dvd {A p : ℕ} (hp : p.Prime) (hA2 : 2 ∣ A) (hpA : ¬ p ∣ A) :
    Nat.Coprime p (2 * A) := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hpA hA2
  exact Nat.Coprime.mul_right ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
    ((Nat.Prime.coprime_iff_not_dvd hp).2 hpA)

theorem card_fiber_quad_le {A B C : ℕ} (hA2 : 2 ∣ A) (hBA : B.Coprime A) {p : ℕ}
    (hp : p.Prime) {H L : ℕ} (hHL : 2 * H ≤ L) (z : ℕ) :
    ((range (p ^ L)).filter fun t =>
      ¬ p ^ H ∣ 2 * A * t + B ∧ quad A B C t % p ^ L = z % p ^ L).card ≤ 2 * p ^ H := by
  have _ := hHL
  by_cases hpA : p ∣ A
  · have h1 : ((range (p ^ L)).filter fun t =>
        ¬ p ^ H ∣ 2 * A * t + B ∧ quad A B C t % p ^ L = z % p ^ L).card ≤ 1 := by
      apply Finset.card_le_one.2
      intro t ht t' ht'
      simp only [Finset.mem_filter, Finset.mem_range] at ht ht'
      exact fiber_quad_dvd hBA hp hpA ht.1 ht'.1 (ht.2.2.trans ht'.2.2.symm)
    exact h1.trans (by have := Nat.one_le_pow H p hp.pos; omega)
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hpA hA2
  have hc : Nat.Coprime p (2 * A) := coprime_two_mul_of_not_dvd hp hA2 hpA
  have hBpos := B_pos_of_coprime hA2 hBA
  set S := (range (p ^ L)).filter fun t =>
    ¬ p ^ H ∣ 2 * A * t + B ∧ quad A B C t % p ^ L = z % p ^ L with hS
  rcases S.eq_empty_or_nonempty with he | ⟨t0, ht0⟩
  · rw [he]; simp
  have ht0' := ht0
  simp only [hS, Finset.mem_filter, Finset.mem_range] at ht0'
  set y0 := 2 * A * t0 + B with hy0
  set s := y0.factorization p with hs
  have hy0ne : y0 ≠ 0 := by omega
  have hsH : s < H := by
    by_contra hcon
    exact ht0'.2.1 ((hp.pow_dvd_iff_le_factorization hy0ne).2 (by omega))
  have hsL : s ≤ L := by omega
  have hq : p ^ L = p ^ (L - s) * p ^ s := by rw [← pow_add]; congr 1; omega
  have hqpos : 0 < p ^ (L - s) := pow_pos hp.pos _
  have hsub : S ⊆ (S.filter fun t => 2 * A * t + B ≡ y0 [MOD p ^ (L - s)]) ∪
      (S.filter fun t => p ^ (L - s) ∣ (2 * A * t + B) + y0) := by
    intro t ht
    have ht' := ht
    simp only [hS, Finset.mem_filter, Finset.mem_range] at ht'
    have hm : quad A B C t0 ≡ quad A B C t [MOD p ^ L] := by
      show quad A B C t0 % p ^ L = quad A B C t % p ^ L
      rw [ht0'.2.2, ht'.2.2]
    have hdiv := Nat.modEq_iff_dvd.1 hm
    have hd : ((p ^ L : ℕ) : ℤ) ∣ (y0 : ℤ) ^ 2 - ((2 * A * t + B : ℕ) : ℤ) ^ 2 := by
      have : (y0 : ℤ) ^ 2 - ((2 * A * t + B : ℕ) : ℤ) ^ 2 =
          (-(4 * A : ℤ)) * ((quad A B C t : ℤ) - quad A B C t0) := by
        rw [hy0]; unfold quad; push_cast; ring
      rw [this]; exact Dvd.dvd.mul_left hdiv _
    have := sq_modEq_cases hp hp2 hy0ne hd
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases this with h | h
    · exact Or.inl ⟨ht, h.symm⟩
    · exact Or.inr ⟨ht, by rwa [add_comm]⟩
  have hSsub : ∀ A' : Finset ℕ, A' ⊆ S → A' ⊆ range (p ^ (L - s) * p ^ s) := by
    intro A' hA' x hx
    have := hA' hx
    rw [← hq]
    simp only [hS, Finset.mem_filter] at this
    exact this.1
  have c1 : (S.filter fun t => 2 * A * t + B ≡ y0 [MOD p ^ (L - s)]).card ≤ p ^ s := by
    apply card_le_of_modEq_range hqpos (hSsub _ (Finset.filter_subset _ _))
    intro t ht t' ht'
    simp only [Finset.mem_filter] at ht ht'
    exact modEq_of_affine_quad hc (ht.2.trans ht'.2.symm)
  have c2 : (S.filter fun t => p ^ (L - s) ∣ (2 * A * t + B) + y0).card ≤ p ^ s := by
    apply card_le_of_modEq_range hqpos (hSsub _ (Finset.filter_subset _ _))
    intro t ht t' ht'
    simp only [Finset.mem_filter] at ht ht'
    apply modEq_of_affine_quad hc
    have e1 : (2 * A * t + B) + y0 ≡ 0 [MOD p ^ (L - s)] := (Nat.modEq_zero_iff_dvd).2 ht.2
    have e2 : (2 * A * t' + B) + y0 ≡ 0 [MOD p ^ (L - s)] := (Nat.modEq_zero_iff_dvd).2 ht'.2
    exact Nat.ModEq.add_right_cancel' y0 (e1.trans e2.symm)
  have hps : p ^ s ≤ p ^ H := Nat.pow_le_pow_right hp.pos hsH.le
  calc S.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ p ^ s + p ^ s := Nat.add_le_add c1 c2
    _ ≤ 2 * p ^ H := by omega

theorem card_R1_quad_le {A B : ℕ} (hA2 : 2 ∣ A) (hBA : B.Coprime A) {p : ℕ} (hp : p.Prime)
    {H L : ℕ} (hH : 1 ≤ H) (hHL : H ≤ L) :
    ((range (p ^ L)).filter fun r => p ^ H ∣ 2 * A * r + B).card ≤ p ^ (L - H) := by
  by_cases hpA : p ∣ A
  · have : (range (p ^ L)).filter (fun r => p ^ H ∣ 2 * A * r + B) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro r _ hd
      have h1 : p ∣ 2 * A * r + B := (dvd_pow_self p (by omega)).trans hd
      exact not_dvd_B_of_dvd_A hBA hp hpA
        ((Nat.dvd_add_right ((hpA.mul_left 2).mul_right r)).1 h1)
    rw [this]; simp
  · have hc := coprime_two_mul_of_not_dvd hp hA2 hpA
    have hq : p ^ L = p ^ H * p ^ (L - H) := by rw [← pow_add]; congr 1; omega
    apply card_le_of_modEq_range (pow_pos hp.pos H)
    · intro x hx
      rw [← hq]; exact (Finset.mem_filter.1 hx).1
    · intro t ht t' ht'
      simp only [Finset.mem_filter] at ht ht'
      apply modEq_of_affine_quad hc
      have e1 : 2 * A * t + B ≡ 0 [MOD p ^ H] := (Nat.modEq_zero_iff_dvd).2 ht.2
      have e2 : 2 * A * t' + B ≡ 0 [MOD p ^ H] := (Nat.modEq_zero_iff_dvd).2 ht'.2
      exact e1.trans e2.symm

theorem card_R2_quad_le {A B C : ℕ} (hA2 : 2 ∣ A) (hBA : B.Coprime A) {p : ℕ}
    (hp : p.Prime) {H L : ℕ} (hHL : 2 * H ≤ L) (S0 : Finset ℕ) :
    (S0.biUnion fun z => (range (p ^ L)).filter fun r =>
      ¬ p ^ H ∣ 2 * A * r + B ∧ quad A B C r % p ^ L = z % p ^ L).card ≤
      S0.card * (2 * p ^ H) := by
  refine Finset.card_biUnion_le.trans ?_
  have := Finset.sum_le_card_nsmul S0 (fun z => ((range (p ^ L)).filter fun r =>
      ¬ p ^ H ∣ 2 * A * r + B ∧ quad A B C r % p ^ L = z % p ^ L).card) (2 * p ^ H)
    (fun z _ => card_fiber_quad_le (C := C) hA2 hBA hp hHL z)
  simpa using this

theorem bad_subset_quad {A B C : ℕ} (hA : 0 < A) {p : ℕ} (hp : p.Prime) (Dv : ℕ → ℕ)
    (m h H L T : ℕ) (hT : p ^ L ≤ T) :
    ((Icc T (2 * T)).filter fun t =>
      ((2 * quad A B C t).choose (quad A B C t)).factorization p < 2 * (Dv t).factorization p)
    ⊆ ((Icc T (2 * T)).filter fun t => m * h < (Dv t).factorization p) ∪
      ((Icc T (2 * T)).filter fun t => t % p ^ L ∈
        ((range (p ^ L)).filter fun r => p ^ H ∣ 2 * A * r + B) ∪
        (((range (p ^ L)).filter fun z => carries p z L < 2 * (m * h)).biUnion fun z =>
          (range (p ^ L)).filter fun r =>
            ¬ p ^ H ∣ 2 * A * r + B ∧ quad A B C r % p ^ L = z % p ^ L)) := by
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at ht ⊢
  obtain ⟨hI, hv⟩ := ht
  by_cases h4 : m * h < (Dv t).factorization p
  · exact Or.inl ⟨hI, h4⟩
  right
  refine ⟨hI, ?_⟩
  have hpL : 0 < p ^ L := pow_pos hp.pos _
  have hr : t % p ^ L < p ^ L := Nat.mod_lt _ hpL
  by_cases hd : p ^ H ∣ 2 * A * (t % p ^ L) + B
  · left
    simp only [Finset.mem_range]
    exact ⟨hr, hd⟩
  · right
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
    have hFt : p ^ L ≤ 2 * quad A B C t := by
      have h1 : t ≤ t ^ 2 := by nlinarith [hI.1, hpL]
      have h2 : t ^ 2 ≤ A * t ^ 2 := Nat.le_mul_of_pos_left _ hA
      unfold quad
      omega
    have hcar := carries_le_factorization hp hFt
    refine ⟨quad A B C t % p ^ L, ⟨Nat.mod_lt _ hpL, ?_⟩, hr, hd, ?_⟩
    · rw [carries_mod]; omega
    · have hm : t % p ^ L ≡ t [MOD p ^ L] := Nat.mod_modEq _ _
      have : quad A B C (t % p ^ L) ≡ quad A B C t [MOD p ^ L] := by
        unfold quad
        exact (((hm.pow 2).mul_left A).add (hm.mul_left B)).add_right C
      rw [this, Nat.mod_mod]

theorem fixed_prime_bad_density_quad {A B C : ℕ} (hA : 0 < A) (hA2 : 2 ∣ A) (hBA : B.Coprime A)
    (Dv : ℕ → ℕ) (m : ℕ) {p : ℕ} (hp : p.Prime)
    (hval : ∀ h T : ℕ, (((Icc T (2 * T)).filter fun t => m * h < (Dv t).factorization p).card : ℝ)
      ≤ m * ((T + 1) / p ^ (h + 1) + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, (((Icc T (2 * T)).filter fun t =>
      ((2 * quad A B C t).choose (quad A B C t)).factorization p
        < 2 * (Dv t).factorization p).card : ℝ) ≤ ε * T := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpos : (0 : ℝ) < p := by linarith
  obtain ⟨n1, hn1⟩ := pow_unbounded_of_one_lt (8 * (m : ℝ) / ε) hpR
  have hh : 8 * (m : ℝ) / ε < (p : ℝ) ^ (n1 + 1) :=
    lt_of_lt_of_le hn1 (pow_le_pow_right₀ hpR.le (by omega))
  obtain ⟨n2, hn2⟩ := pow_unbounded_of_one_lt (8 / ε) hpR
  have hH : 8 / ε < (p : ℝ) ^ (n2 + 1) :=
    lt_of_lt_of_le hn2 (pow_le_pow_right₀ hpR.le (by omega))
  have hpH : (0 : ℝ) < (p : ℝ) ^ (n2 + 1) := by positivity
  have ht := tendsto_card_few_carries hp (2 * (m * n1))
  have hev := ht.eventually_lt_const (show (0 : ℝ) < ε / (16 * (p : ℝ) ^ (n2 + 1)) by
    positivity)
  obtain ⟨L, hL1, hL2⟩ := (hev.and (eventually_ge_atTop (2 * (n2 + 1)))).exists
  set S0 := (range (p ^ L)).filter fun z => carries p z L < 2 * (m * n1) with hS0
  set Cres : ℝ := (p : ℝ) ^ (L - (n2 + 1)) + (S0.card : ℝ) * (2 * (p : ℝ) ^ (n2 + 1)) with hCres
  have hCres0 : 0 ≤ Cres := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (ε / 8 + m + Cres) / ε)
  rw [eventually_atTop]
  refine ⟨max N (p ^ L), fun T hT => ?_⟩
  have hTN : (N : ℝ) ≤ T := by exact_mod_cast (le_max_left _ _).trans hT
  have hTL : p ^ L ≤ T := (le_max_right _ _).trans hT
  have hpL : 0 < p ^ L := pow_pos hp.pos _
  have hQ : (0 : ℝ) < (p : ℝ) ^ L := by positivity
  -- natural-number count
  have hsub := bad_subset_quad (B := B) (C := C) hA hp Dv m n1 (n2 + 1) L T hTL
  have hC := card_Icc_filter_mod_le hpL T
    (((range (p ^ L)).filter fun r => p ^ (n2 + 1) ∣ 2 * A * r + B) ∪
      (S0.biUnion fun z => (range (p ^ L)).filter fun r =>
        ¬ p ^ (n2 + 1) ∣ 2 * A * r + B ∧ quad A B C r % p ^ L = z % p ^ L))
  have hR1 := card_R1_quad_le hA2 hBA hp (show 1 ≤ n2 + 1 by omega) (show n2 + 1 ≤ L by omega)
  have hR2 := card_R2_quad_le (C := C) hA2 hBA hp (show 2 * (n2 + 1) ≤ L by omega) S0
  have hU := Finset.card_union_le
    ((range (p ^ L)).filter fun r => p ^ (n2 + 1) ∣ 2 * A * r + B)
    (S0.biUnion fun z => (range (p ^ L)).filter fun r =>
        ¬ p ^ (n2 + 1) ∣ 2 * A * r + B ∧ quad A B C r % p ^ L = z % p ^ L)
  have hnat : ((Icc T (2 * T)).filter fun t =>
      ((2 * quad A B C t).choose (quad A B C t)).factorization p
        < 2 * (Dv t).factorization p).card
      ≤ ((Icc T (2 * T)).filter fun t => m * n1 < (Dv t).factorization p).card
        + (p ^ (L - (n2 + 1)) + S0.card * (2 * p ^ (n2 + 1))) * (T / p ^ L + 1) := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    refine Nat.add_le_add_left (hC.trans (Nat.mul_le_mul_right _ (hU.trans ?_))) _
    exact Nat.add_le_add hR1 hR2
  have hcast : (T / p ^ L : ℕ) ≤ (T : ℝ) / (p : ℝ) ^ L := by
    have := (Nat.cast_div_le (α := ℝ) (m := T) (n := p ^ L))
    simpa using this
  have hreal : ((((Icc T (2 * T)).filter fun t =>
      ((2 * quad A B C t).choose (quad A B C t)).factorization p
        < 2 * (Dv t).factorization p).card : ℕ) : ℝ)
      ≤ (((Icc T (2 * T)).filter fun t => m * n1 < (Dv t).factorization p).card : ℝ)
        + Cres * ((T : ℝ) / (p : ℝ) ^ L + 1) := by
    have := (Nat.cast_le (α := ℝ)).2 hnat
    push_cast at this
    refine this.trans ?_
    gcongr
  have hV := hval n1 T
  -- constants
  have hq0 : (0 : ℝ) < (p : ℝ) ^ (n1 + 1) := by positivity
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hq : (m : ℝ) / (p : ℝ) ^ (n1 + 1) ≤ ε / 8 := by
    rw [div_le_iff₀ hq0]
    rw [div_lt_iff₀ hε] at hh
    nlinarith
  have hH' : 8 ≤ ε * (p : ℝ) ^ (n2 + 1) := by
    rw [div_lt_iff₀ hε] at hH; linarith
  have hpow : (p : ℝ) ^ L = (p : ℝ) ^ (L - (n2 + 1)) * (p : ℝ) ^ (n2 + 1) := by
    rw [← pow_add]; congr 1; omega
  have hA' : (p : ℝ) ^ (L - (n2 + 1)) ≤ ε / 8 * (p : ℝ) ^ L := by
    rw [hpow]
    have : (0 : ℝ) ≤ (p : ℝ) ^ (L - (n2 + 1)) := by positivity
    nlinarith
  have hB' : (S0.card : ℝ) * (2 * (p : ℝ) ^ (n2 + 1)) ≤ ε / 8 * (p : ℝ) ^ L := by
    rw [div_lt_iff₀ (by positivity)] at hL1
    have : (S0.card : ℝ) < ε / (16 * (p : ℝ) ^ (n2 + 1)) * (p : ℝ) ^ L := hL1
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)] at this
    nlinarith
  have hCQ : Cres ≤ ε / 4 * (p : ℝ) ^ L := by rw [hCres]; linarith
  have hD : Cres * ((T : ℝ) / (p : ℝ) ^ L + 1) ≤ ε / 4 * T + Cres := by
    have : Cres * ((T : ℝ) / (p : ℝ) ^ L) ≤ ε / 4 * T := by
      rw [← mul_div_assoc, div_le_iff₀ hQ]
      have : (0 : ℝ) ≤ T := Nat.cast_nonneg _
      nlinarith
    linarith
  have hE : (m : ℝ) * (((T : ℝ) + 1) / (p : ℝ) ^ (n1 + 1) + 1) ≤ ε / 8 * (T + 1) + m := by
    have e : (m : ℝ) * (((T : ℝ) + 1) / (p : ℝ) ^ (n1 + 1) + 1)
        = (m : ℝ) / (p : ℝ) ^ (n1 + 1) * (T + 1) + m := by ring
    rw [e]
    have : (0 : ℝ) ≤ (T : ℝ) + 1 := by positivity
    exact add_le_add_left (mul_le_mul_of_nonneg_right hq this) _
  have hTε : 2 * (ε / 8 + m + Cres) < ε * T := by
    rw [div_lt_iff₀ hε] at hN
    have := mul_le_mul_of_nonneg_left hTN hε.le
    linarith only [hN, this]
  linarith only [hreal, hV, hD, hE, hTε, hCres0]

/-- The original `fixed_prime_bad_density`, as the case `A = 6`, `B = 11`, `C = 3`, `m = 4`,
`Dv = (F + 1)(F + 2)` of `fixed_prime_bad_density_quad`. -/
theorem fixed_prime_bad_density_of_quad {p : ℕ} (hp : p.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, (((Icc T (2 * T)).filter fun t =>
      ((2 * F t).choose (F t)).factorization p < 2 * ((F t + 1) * (F t + 2)).factorization p).card
        : ℝ) ≤ ε * T := by
  have := fixed_prime_bad_density_quad (A := 6) (B := 11) (C := 3) (by norm_num) (by norm_num)
    (by decide) (fun t => (F t + 1) * (F t + 2)) 4 hp
    (fun h T => by rw [Nat.cast_ofNat]; exact card_valuation_large_le hp h T) hε
  rw [F_eq_quad]
  exact this

/-- The hypotheses on `A = 210` and `B = 391` of the `k = 3` family. -/
theorem k3_quad_hypotheses : 0 < 210 ∧ 2 ∣ 210 ∧ Nat.Coprime 391 210 := by
  exact ⟨by norm_num, by norm_num, by decide⟩

end Erdos727

end
