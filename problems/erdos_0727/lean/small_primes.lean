module

public import problems.erdos_0727.lean.family
public import problems.erdos_0727.lean.quadratic.small_primes

/-!
# Lemma 2 of the note: small growing primes

The `t ∈ [T, 2T]` that fail at some prime `7 ≤ p ≤ T^δ` dividing `(n+1)(n+2)` number
at most `ε(δ)·T`, with `ε(δ) → 0`.

* `rootSet p`: the residues mod `p` of the roots of the four factors. It has at most four
  elements, and `12t + 11 ≡ 5, −5, −1, 1` at them (`not_dvd_of_mem_rootSet`).
* `card_bad_prime_real`: for `p ^ (M + 1) ≤ T`, at most `12 (T + 1) (4/7)^M / p` values of
  `t` have `p ∣ (n+1)(n+2)` and `v_p(C(2n, n)) < 2`.
* `small_primes_bad`: Lemma 2, from `small_primes_bad_of` with `p₀ = 7` and `c = 12`.
-/

@[expose] public section

namespace Erdos727

open Finset Filter

/-- Residues mod `p` of the roots of `(2t+1)(3t+4)(t+1)(6t+5)`. -/
def rootSet (p : ℕ) : Finset ℕ :=
  (range p).filter fun a => p ∣ (2 * a + 1) * (3 * a + 4) * (a + 1) * (6 * a + 5)

theorem card_rootSet_le {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) : (rootSet p).card ≤ 4 := by
  classical
  have n2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have n3 : ¬ p ∣ 3 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have n6 : ¬ p ∣ 6 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have n1 : ¬ p ∣ 1 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have e1 := card_root_le_one (d := 1) hp n2
  have e2 := card_root_le_one (d := 4) hp n3
  have e3 := card_root_le_one (d := 1) hp n1
  have e4 := card_root_le_one (d := 5) hp n6
  have hsub : rootSet p ⊆ (((range p).filter fun a => p ∣ 2 * a + 1) ∪
      ((range p).filter fun a => p ∣ 3 * a + 4)) ∪
      (((range p).filter fun a => p ∣ 1 * a + 1) ∪ ((range p).filter fun a => p ∣ 6 * a + 5)) := by
    intro a ha
    simp only [rootSet, mem_filter, mem_union, mem_range] at ha ⊢
    obtain ⟨h1, h2⟩ := ha
    rcases hp.dvd_mul.1 h2 with h | h
    · rcases hp.dvd_mul.1 h with h | h
      · rcases hp.dvd_mul.1 h with h | h
        · exact Or.inl (Or.inl ⟨h1, h⟩)
        · exact Or.inl (Or.inr ⟨h1, h⟩)
      · exact Or.inr (Or.inl ⟨h1, by rwa [one_mul]⟩)
    · exact Or.inr (Or.inr ⟨h1, h⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have := card_union_le ((range p).filter fun a => p ∣ 2 * a + 1)
    ((range p).filter fun a => p ∣ 3 * a + 4)
  have := card_union_le ((range p).filter fun a => p ∣ 1 * a + 1)
    ((range p).filter fun a => p ∣ 6 * a + 5)
  omega

theorem not_dvd_of_mem_rootSet {p a : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (ha : a ∈ rootSet p) :
    ¬ p ∣ 12 * a + 11 := by
  intro h2
  simp only [rootSet, mem_filter] at ha
  have h5 : ¬ p ∣ 5 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have h1' : ¬ p ∣ 1 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  rcases hp.dvd_mul.1 ha.2 with h | h
  · rcases hp.dvd_mul.1 h with h | h
    · rcases hp.dvd_mul.1 h with h | h
      · apply h5
        rw [show 12 * a + 11 = 6 * (2 * a + 1) + 5 by ring] at h2
        exact (Nat.dvd_add_right (h.mul_left 6)).1 h2
      · apply h5
        have : 4 * (3 * a + 4) = (12 * a + 11) + 5 := by ring
        have h' := h.mul_left 4
        rw [this] at h'
        exact (Nat.dvd_add_right h2).1 h'
    · apply h1'
      have : 12 * (a + 1) = (12 * a + 11) + 1 := by ring
      have h' := h.mul_left 12
      rw [this] at h'
      exact (Nat.dvd_add_right h2).1 h'
  · apply h1'
    rw [show 12 * a + 11 = 2 * (6 * a + 5) + 1 by ring] at h2
    exact (Nat.dvd_add_right (h.mul_left 2)).1 h2

open Classical in
theorem card_bad_prime_le {p T L : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hL : 1 ≤ L)
    (hpL : p ^ L ≤ T) :
    ((Icc T (2 * T)).filter fun t => p ∣ (F t + 1) * (F t + 2) ∧
      ((2 * F t).choose (F t)).factorization p < 2).card ≤
      4 * (((p + 1) / 2) ^ (L - 1) * (T / p ^ L + 2)) := by
  have hsub : ((Icc T (2 * T)).filter fun t => p ∣ (F t + 1) * (F t + 2) ∧
      ((2 * F t).choose (F t)).factorization p < 2) ⊆
      (rootSet p).biUnion fun a => (Icc T (2 * T)).filter fun t =>
        t % p = a ∧ ∀ i ∈ Icc 2 L, 2 * (quad 6 11 3 t % p ^ i) < p ^ i := by
    intro t ht
    simp only [mem_filter, mem_Icc] at ht
    obtain ⟨⟨htT, ht2⟩, hdvd, hv⟩ := ht
    simp only [mem_biUnion, mem_filter, mem_Icc]
    refine ⟨t % p, ?_, ⟨⟨htT, ht2⟩, rfl, ?_⟩⟩
    · simp only [rootSet, mem_filter, mem_range]
      refine ⟨Nat.mod_lt _ hp.pos, ?_⟩
      have hQ : (F t + 1) * (F t + 2) =
          (2 * t + 1) * (3 * t + 4) * (t + 1) * (6 * t + 5) := by
        rw [family_succ, family_add_two]; ring
      rw [hQ] at hdvd
      have hm : t % p ≡ t [MOD p] := Nat.mod_modEq t p
      have hQm : (2 * (t % p) + 1) * (3 * (t % p) + 4) * (t % p + 1) * (6 * (t % p) + 5) ≡
          (2 * t + 1) * (3 * t + 4) * (t + 1) * (6 * t + 5) [MOD p] :=
        ((((hm.mul_left 2).add_right 1).mul ((hm.mul_left 3).add_right 4)).mul
          (hm.add_right 1)).mul ((hm.mul_left 6).add_right 5)
      exact (hQm.dvd_iff dvd_rfl).2 hdvd
    · intro i hi
      rw [← F_eq_quad]
      by_contra hcar
      push Not at hcar
      have hFt : T ≤ F t := by unfold F; nlinarith
      have hpi : p ^ i ≤ p ^ L := Nat.pow_le_pow_right hp.pos hi.2
      have hd12 : p ∣ F t + 1 ∨ p ∣ F t + 2 := by
        rcases hp.dvd_mul.1 hdvd with h | h
        · exact Or.inl h
        · exact Or.inr h
      have c1 : p ^ 1 ≤ 2 * (F t % p ^ 1) := by
        rw [pow_one]
        rcases hd12 with h | h
        · exact carry_one_of_dvd_succ hp.two_le h
        · exact carry_one_of_dvd_add_two (by omega) h
      have := two_le_factorization_choose hp (le_refl 1) (by omega) (by omega) c1 hcar
      have hC : (2 * F t).choose (F t) ≠ 0 := (Nat.choose_pos (by omega)).ne'
      rw [hp.pow_dvd_iff_le_factorization hC] at this
      omega
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul (rootSet p) _ (((p + 1) / 2) ^ (L - 1) * (T / p ^ L + 2))
    fun a ha => ?_).trans ?_
  · have ha' := ha
    simp only [rootSet, mem_filter, mem_range] at ha'
    exact card_class_le_quad hp hL ha'.1 (not_dvd_of_mem_rootSet hp hp7 ha)
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_rootSet_le hp hp7)

open Classical in
theorem card_bad_prime_real {p T M : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpL : p ^ (M + 1) ≤ T) :
    (((Icc T (2 * T)).filter fun t => p ∣ (F t + 1) * (F t + 2) ∧
      ((2 * F t).choose (F t)).factorization p < 2).card : ℝ) ≤
      12 * ((T : ℝ) + 1) * (4 / 7) ^ M / p := by
  have h := card_bad_prime_le hp hp7 (L := M + 1) (by omega) hpL
  simp only [Nat.add_sub_cancel] at h
  have h' : (((Icc T (2 * T)).filter fun t => p ∣ (F t + 1) * (F t + 2) ∧
      ((2 * F t).choose (F t)).factorization p < 2).card : ℝ) ≤
      4 * ((((p + 1) / 2 : ℕ) : ℝ) ^ M * (((T / p ^ (M + 1) : ℕ) : ℝ) + 2)) := by
    exact_mod_cast h
  have hP : (7 : ℝ) ≤ p := by exact_mod_cast hp7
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
    _ ≤ 4 * (((4 / 7 * (p : ℝ)) ^ M) * (3 * ((T : ℝ) + 1) / ((p : ℝ) ^ M * p))) := by
        gcongr
    _ = 12 * ((T : ℝ) + 1) * (4 / 7) ^ M / p := by
        rw [mul_pow]; field_simp; norm_num

open Classical in
theorem small_primes_bad {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ T : ℕ in atTop, (((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ (p : ℝ) ≤ (T : ℝ) ^ δ ∧ p ∣ (F t + 1) * (F t + 2) ∧
        ((2 * F t).choose (F t)).factorization p < 2).card : ℝ) ≤ ε * T := by
  obtain ⟨δ, hδ, h⟩ := small_primes_bad_of
    (fun p t => p ∣ (F t + 1) * (F t + 2) ∧ ((2 * F t).choose (F t)).factorization p < 2)
    (p₀ := 7) le_rfl (c := 12) (by norm_num)
    (fun p T M hp hp7 hpL => card_bad_prime_real hp hp7 hpL) hε
  exact ⟨δ, hδ, by simpa only [and_assoc] using h⟩

end Erdos727

end
