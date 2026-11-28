module

public import problems.erdos_0727.lean.k3.family
public import problems.erdos_0727.lean.kummer
public import problems.erdos_0727.lean.quadratic.small_primes

/-!
# Erdős #727, k = 3: small growing primes

The `t ∈ [T, 2T]` that fail at some prime `43 ≤ p ≤ T^δ` dividing `(n+1)(n+2)(n+3)` number
at most `ε(δ)·T`, with `ε(δ) → 0`, for `n = F t = 210t² + 391t + 179`.

* `rootSet p`: the residues mod `p` of the roots of the six linear forms. It has at most
  six elements, and `420a + 391` is a unit at each of them (`not_dvd_of_mem_rootSet`).
* `card_bad_prime_real`: for `p ^ (M + 1) ≤ T`, at most `18 (T + 1) (4/7)^M / p` values of
  `t` have `p ∣ (n+1)(n+2)(n+3)` and `v_p(C(2n, n)) < 2`.
* `small_primes_bad`: Lemma 2, from `small_primes_bad_of` with `p₀ = 43` and `c = 18`.
-/

@[expose] public section

namespace Erdos727.K3

open Finset Filter

/-- Residues mod `p` of the roots of the six linear forms. -/
def rootSet (p : ℕ) : Finset ℕ :=
  (range p).filter fun a => p ∣ (6 * a + 5) * (35 * a + 36) * (a + 1) * (210 * a + 181) *
    (14 * a + 13) * (15 * a + 14)

theorem card_rootSet_le {p : ℕ} (hp : p.Prime) (h43 : 43 ≤ p) : (rootSet p).card ≤ 6 := by
  classical
  have nl : ∀ {a b : ℕ}, (a, b) ∈ forms → ¬ p ∣ a := fun h => not_dvd_leading hp h43 h
  have e1 := Erdos727.card_root_le_one (d := 5) hp (nl (a := 6) (b := 5) (by simp [forms]))
  have e2 := Erdos727.card_root_le_one (d := 36) hp (nl (a := 35) (b := 36) (by simp [forms]))
  have e3 := Erdos727.card_root_le_one (d := 1) hp (nl (a := 1) (b := 1) (by simp [forms]))
  have e4 := Erdos727.card_root_le_one (d := 181) hp (nl (a := 210) (b := 181) (by simp [forms]))
  have e5 := Erdos727.card_root_le_one (d := 13) hp (nl (a := 14) (b := 13) (by simp [forms]))
  have e6 := Erdos727.card_root_le_one (d := 14) hp (nl (a := 15) (b := 14) (by simp [forms]))
  have hsub : rootSet p ⊆ ((((range p).filter fun a => p ∣ 6 * a + 5) ∪
      ((range p).filter fun a => p ∣ 35 * a + 36)) ∪
      (((range p).filter fun a => p ∣ 1 * a + 1) ∪ ((range p).filter fun a => p ∣ 210 * a + 181)))
      ∪ (((range p).filter fun a => p ∣ 14 * a + 13) ∪
        ((range p).filter fun a => p ∣ 15 * a + 14)) := by
    intro a ha
    simp only [rootSet, mem_filter, mem_union, mem_range] at ha ⊢
    obtain ⟨h1, h2⟩ := ha
    rcases hp.dvd_mul.1 h2 with h | h
    · rcases hp.dvd_mul.1 h with h | h
      · rcases hp.dvd_mul.1 h with h | h
        · rcases hp.dvd_mul.1 h with h | h
          · rcases hp.dvd_mul.1 h with h | h
            · exact Or.inl (Or.inl (Or.inl ⟨h1, h⟩))
            · exact Or.inl (Or.inl (Or.inr ⟨h1, h⟩))
          · exact Or.inl (Or.inr (Or.inl ⟨h1, by rwa [one_mul]⟩))
        · exact Or.inl (Or.inr (Or.inr ⟨h1, h⟩))
      · exact Or.inr (Or.inl ⟨h1, h⟩)
    · exact Or.inr (Or.inr ⟨h1, h⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have := card_union_le ((range p).filter fun a => p ∣ 6 * a + 5)
    ((range p).filter fun a => p ∣ 35 * a + 36)
  have := card_union_le ((range p).filter fun a => p ∣ 1 * a + 1)
    ((range p).filter fun a => p ∣ 210 * a + 181)
  have := card_union_le ((range p).filter fun a => p ∣ 14 * a + 13)
    ((range p).filter fun a => p ∣ 15 * a + 14)
  have := card_union_le (((range p).filter fun a => p ∣ 6 * a + 5) ∪
      ((range p).filter fun a => p ∣ 35 * a + 36))
    (((range p).filter fun a => p ∣ 1 * a + 1) ∪ ((range p).filter fun a => p ∣ 210 * a + 181))
  omega

theorem not_dvd_of_mem_rootSet {p a : ℕ} (hp : p.Prime) (h43 : 43 ≤ p) (ha : a ∈ rootSet p) :
    ¬ p ∣ 2 * 210 * a + 391 := by
  have e : 2 * 210 * a + 391 = 420 * a + 391 := by ring
  rw [e]
  simp only [rootSet, mem_filter] at ha
  rcases hp.dvd_mul.1 ha.2 with h | h
  · rcases hp.dvd_mul.1 h with h | h
    · rcases hp.dvd_mul.1 h with h | h
      · rcases hp.dvd_mul.1 h with h | h
        · rcases hp.dvd_mul.1 h with h | h
          · exact not_dvd_lin hp h43 (a := 6) (b := 5) (by simp [forms]) h
          · exact not_dvd_lin hp h43 (a := 35) (b := 36) (by simp [forms]) h
        · exact not_dvd_lin hp h43 (a := 1) (b := 1) (by simp [forms]) (by simpa using h)
      · exact not_dvd_lin hp h43 (a := 210) (b := 181) (by simp [forms]) h
    · exact not_dvd_lin hp h43 (a := 14) (b := 13) (by simp [forms]) h
  · exact not_dvd_lin hp h43 (a := 15) (b := 14) (by simp [forms]) h

open Classical in
theorem card_bad_prime_le {p T L : ℕ} (hp : p.Prime) (h43 : 43 ≤ p) (hL : 1 ≤ L)
    (hpL : p ^ L ≤ T) :
    ((Icc T (2 * T)).filter fun t => p ∣ (F t + 1) * (F t + 2) * (F t + 3) ∧
      ((2 * F t).choose (F t)).factorization p < 2).card ≤
      6 * (((p + 1) / 2) ^ (L - 1) * (T / p ^ L + 2)) := by
  have hsub : ((Icc T (2 * T)).filter fun t => p ∣ (F t + 1) * (F t + 2) * (F t + 3) ∧
      ((2 * F t).choose (F t)).factorization p < 2) ⊆
      (rootSet p).biUnion fun a => (Icc T (2 * T)).filter fun t =>
        t % p = a ∧ ∀ i ∈ Icc 2 L, 2 * (quad 210 391 179 t % p ^ i) < p ^ i := by
    intro t ht
    simp only [mem_filter, mem_Icc] at ht
    obtain ⟨⟨htT, ht2⟩, hdvd, hv⟩ := ht
    simp only [mem_biUnion, mem_filter, mem_Icc]
    refine ⟨t % p, ?_, ⟨⟨htT, ht2⟩, rfl, ?_⟩⟩
    · simp only [rootSet, mem_filter, mem_range]
      refine ⟨Nat.mod_lt _ hp.pos, ?_⟩
      have hQ : (F t + 1) * (F t + 2) * (F t + 3) =
          (6 * t + 5) * (35 * t + 36) * (t + 1) * (210 * t + 181) *
            (14 * t + 13) * (15 * t + 14) := by
        rw [family_succ, family_add_two, family_add_three]; ring
      rw [hQ] at hdvd
      have hm : t % p ≡ t [MOD p] := Nat.mod_modEq t p
      have hQm : (6 * (t % p) + 5) * (35 * (t % p) + 36) * (t % p + 1) * (210 * (t % p) + 181) *
            (14 * (t % p) + 13) * (15 * (t % p) + 14) ≡
          (6 * t + 5) * (35 * t + 36) * (t + 1) * (210 * t + 181) *
            (14 * t + 13) * (15 * t + 14) [MOD p] :=
        ((((((hm.mul_left 6).add_right 5).mul ((hm.mul_left 35).add_right 36)).mul
          (hm.add_right 1)).mul ((hm.mul_left 210).add_right 181)).mul
          ((hm.mul_left 14).add_right 13)).mul ((hm.mul_left 15).add_right 14)
      exact (hQm.dvd_iff dvd_rfl).2 hdvd
    · intro i hi
      rw [← F_eq_quad]
      by_contra hcar
      push Not at hcar
      have hFt : T ≤ F t := by unfold F; nlinarith
      have hpi : p ^ i ≤ p ^ L := Nat.pow_le_pow_right hp.pos hi.2
      have hd123 : p ∣ F t + 1 ∨ p ∣ F t + 2 ∨ p ∣ F t + 3 := by
        rcases hp.dvd_mul.1 hdvd with h | h
        · rcases hp.dvd_mul.1 h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have c1 : p ^ 1 ≤ 2 * (F t % p ^ 1) := by
        rw [pow_one]
        rcases hd123 with h | h | h
        · exact carry_one_of_dvd_succ hp.two_le h
        · exact carry_one_of_dvd_add_two (by omega) h
        · exact carry_one_of_dvd_add_three (by omega) h
      have := Erdos727.two_le_factorization_choose hp (le_refl 1) (by omega) (by omega) c1 hcar
      have hC : (2 * F t).choose (F t) ≠ 0 := (Nat.choose_pos (by omega)).ne'
      rw [hp.pow_dvd_iff_le_factorization hC] at this
      omega
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul (rootSet p) _ (((p + 1) / 2) ^ (L - 1) * (T / p ^ L + 2))
    fun a ha => ?_).trans ?_
  · have ha' := ha
    simp only [rootSet, mem_filter, mem_range] at ha'
    exact Erdos727.card_class_le_quad hp hL ha'.1 (not_dvd_of_mem_rootSet hp h43 ha)
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_rootSet_le hp h43)

open Classical in
theorem card_bad_prime_real {p T M : ℕ} (hp : p.Prime) (h43 : 43 ≤ p)
    (hpL : p ^ (M + 1) ≤ T) :
    (((Icc T (2 * T)).filter fun t => p ∣ (F t + 1) * (F t + 2) * (F t + 3) ∧
      ((2 * F t).choose (F t)).factorization p < 2).card : ℝ) ≤
      18 * ((T : ℝ) + 1) * (4 / 7) ^ M / p := by
  have h := card_bad_prime_le hp h43 (L := M + 1) (by omega) hpL
  simp only [Nat.add_sub_cancel] at h
  have h' : (((Icc T (2 * T)).filter fun t => p ∣ (F t + 1) * (F t + 2) * (F t + 3) ∧
      ((2 * F t).choose (F t)).factorization p < 2).card : ℝ) ≤
      6 * ((((p + 1) / 2 : ℕ) : ℝ) ^ M * (((T / p ^ (M + 1) : ℕ) : ℝ) + 2)) := by
    exact_mod_cast h
  have hP : (7 : ℝ) ≤ p := by exact_mod_cast (show 7 ≤ p by omega)
  have hP0 : (0 : ℝ) < p := by linarith
  have hQ : (0 : ℝ) < (p : ℝ) ^ M * p := by positivity
  have hQT : (p : ℝ) ^ M * p ≤ T := by
    have : ((p ^ (M + 1) : ℕ) : ℝ) ≤ T := by exact_mod_cast hpL
    simpa [pow_succ] using this
  have hX : (((T / p ^ (M + 1) : ℕ) : ℝ) + 2) ≤ 3 * ((T : ℝ) + 1) / ((p : ℝ) ^ M * p) := by
    have h1 : ((T / p ^ (M + 1) : ℕ) : ℝ) ≤ (T : ℝ) / ((p : ℝ) ^ M * p) := by
      have := Nat.cast_div_le (α := ℝ) (m := T) (n := p ^ (M + 1))
      simpa [pow_succ] using this
    have h2 : (T : ℝ) / ((p : ℝ) ^ M * p) + 2 ≤ 3 * ((T : ℝ) + 1) / ((p : ℝ) ^ M * p) := by
      rw [div_add' _ _ _ hQ.ne', div_le_div_iff_of_pos_right hQ]
      nlinarith
    linarith
  have hh : (((p + 1) / 2 : ℕ) : ℝ) ≤ 4 / 7 * p := by
    have : 2 * ((p + 1) / 2) ≤ p + 1 := Nat.mul_div_le _ _
    have : (2 : ℝ) * (((p + 1) / 2 : ℕ) : ℝ) ≤ p + 1 := by exact_mod_cast this
    linarith
  have hh0 : (0 : ℝ) ≤ (((p + 1) / 2 : ℕ) : ℝ) := by positivity
  calc _ ≤ _ := h'
    _ ≤ 6 * (((4 / 7 * (p : ℝ)) ^ M) * (3 * ((T : ℝ) + 1) / ((p : ℝ) ^ M * p))) := by
        gcongr
    _ = 18 * ((T : ℝ) + 1) * (4 / 7) ^ M / p := by
        rw [mul_pow]; field_simp; norm_num

open Classical in
theorem small_primes_bad {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℕ in atTop, (((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ 43 ≤ p ∧ (p : ℝ) ≤ (T : ℝ) ^ δ ∧
        p ∣ (F t + 1) * (F t + 2) * (F t + 3) ∧
        ((2 * F t).choose (F t)).factorization p < 2).card : ℝ) ≤ ε * T := by
  obtain ⟨δ, hδ, h⟩ := Erdos727.small_primes_bad_of
    (fun p t => p ∣ (F t + 1) * (F t + 2) * (F t + 3) ∧
      ((2 * F t).choose (F t)).factorization p < 2)
    (p₀ := 43) (by norm_num) (c := 18) (by norm_num)
    (fun p T M hp hp43 hpL => card_bad_prime_real hp hp43 hpL) hε
  exact ⟨δ, hδ, by simpa only [and_assoc] using h⟩

end Erdos727.K3

end
