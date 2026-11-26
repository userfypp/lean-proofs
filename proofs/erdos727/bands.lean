module

public import proofs.erdos727.digits
public import proofs.erdos727.analytic.primeSums
public import proofs.erdos727.fixedPrimes

/-!
# Sección 9 de la nota: primos por debajo de `√T`, y sección 5

* `card_bad_band_le`: en la banda `T^(2/(J+1)+η) < p ≤ T^(2/J−η)`, `J ≥ 4`, los `t` que
  fallan en algún primo `p ≥ 7` de `(n+1)(n+2)` son como mucho
  `(4·2^(1−J)·log((2/J−η)/(2/(J+1)+η)) + ε)·T` (lema 3 y Mertens).
* `card_divisible_range_le`: en cualquier rango `T^a < p ≤ T^b`, los `t` con algún
  primo del rango en `(n+1)(n+2)` son como mucho `(4·log(b/a) + ε)·T`. Sirve para los
  bordes entre bandas.
* `card_sq_dvd_le`: los `t` con `p² ∣ (n+1)(n+2)` para algún primo `p > P ≥ 7` son como
  mucho `4T/P + o(T)` (sección 5).
-/

@[expose] public section

namespace Proofs.Erdos727

open Finset Filter Real


/-- The four linear factors `a t + b` of `(F t + 1)(F t + 2)`. -/
def forms : Finset (ℕ × ℕ) := {(2, 1), (3, 4), (1, 1), (6, 5)}

theorem mem_forms {a b : ℕ} : (a, b) ∈ forms ↔
    (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 4) ∨ (a = 1 ∧ b = 1) ∨ (a = 6 ∧ b = 5) := by
  simp [forms]

theorem card_forms : forms.card = 4 := by decide

theorem not_dvd_leading {p a b : ℕ} (hp7 : 7 ≤ p) (h : (a, b) ∈ forms) : ¬ p ∣ a := by
  rw [mem_forms] at h
  intro hd
  have := Nat.le_of_dvd (by omega) hd
  omega

theorem exists_form_of_dvd {p t : ℕ} (hp : p.Prime) (h : p ∣ (F t + 1) * (F t + 2)) :
    ∃ ab ∈ forms, p ∣ ab.1 * t + ab.2 := by
  rw [family_succ, family_add_two] at h
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact ⟨(2, 1), by simp [forms], by simpa using h⟩
    · exact ⟨(3, 4), by simp [forms], by simpa using h⟩
  · rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact ⟨(1, 1), by simp [forms], by simpa using h⟩
    · exact ⟨(6, 5), by simp [forms], by simpa using h⟩

theorem not_dvd_twelve {p a b t : ℕ} (hp7 : 7 ≤ p) (hab : (a, b) ∈ forms) (h : p ∣ a * t + b) :
    ¬ p ∣ 12 * t + 11 := by
  intro h12
  have small : ∀ c : ℕ, 0 < c → c ≤ 6 → p ∣ c → False := fun c hc hc6 hd => by
    have := Nat.le_of_dvd hc hd
    omega
  rw [mem_forms] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h6 := h.mul_left 6
    have e : 12 * t + 11 = 6 * (2 * t + 1) + 5 := by ring
    rw [e] at h12
    exact small 5 (by norm_num) (by norm_num) ((Nat.dvd_add_right h6).1 h12)
  · have h4 := h.mul_left 4
    have e : 4 * (3 * t + 4) = (12 * t + 11) + 5 := by ring
    rw [e] at h4
    exact small 5 (by norm_num) (by norm_num) ((Nat.dvd_add_right h12).1 h4)
  · have h4 := h.mul_left 12
    have e : 12 * (1 * t + 1) = (12 * t + 11) + 1 := by ring
    rw [e] at h4
    exact small 1 (by norm_num) (by norm_num) ((Nat.dvd_add_right h12).1 h4)
  · have h4 := h.mul_left 2
    have e : 12 * t + 11 = 2 * (6 * t + 5) + 1 := by ring
    rw [e] at h12
    exact small 1 (by norm_num) (by norm_num) ((Nat.dvd_add_right h4).1 h12)

theorem mod_eq_of_dvd_form {p a b t t' : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hab : (a, b) ∈ forms)
    (h : p ∣ a * t + b) (h' : p ∣ a * t' + b) : t % p = t' % p := by
  have h1 : a * t + b ≡ a * t' + b [MOD p] :=
    (Nat.modEq_zero_iff_dvd.2 h).trans (Nat.modEq_zero_iff_dvd.2 h').symm
  have h2 : a * t ≡ a * t' [MOD p] := Nat.ModEq.add_right_cancel' b h1
  have hc : Nat.Coprime p a := (hp.coprime_iff_not_dvd).2 (not_dvd_leading hp7 hab)
  exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one h2

theorem dvd_prod_of_form {p a b t : ℕ} (hab : (a, b) ∈ forms) (h : p ∣ a * t + b) :
    p ∣ (F t + 1) * (F t + 2) := by
  rw [family_succ, family_add_two]
  rw [mem_forms] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (h.mul_right _).mul_right _
  · exact (h.mul_left _).mul_right _
  · simp only [one_mul] at h
    exact (h.mul_right _).mul_left _
  · exact (h.mul_left _).mul_left _

theorem sq_dvd_of_not_dvd {p x y : ℕ} (hp : p.Prime) (h : p ^ 2 ∣ x * y) (hy : ¬ p ∣ y) :
    p ^ 2 ∣ x :=
  (Nat.Coprime.pow_left 2 ((hp.coprime_iff_not_dvd).2 hy)).dvd_of_dvd_mul_right h

theorem dvd_of_lin {p x y c m n : ℕ} (hx : p ∣ x) (hy : p ∣ y) (e : m * x + c = n * y) :
    p ∣ c := by
  have h1 : p ∣ m * x := hx.mul_left m
  have h2 : p ∣ n * y := hy.mul_left n
  rw [← e] at h2
  exact (Nat.dvd_add_right h1).1 h2

theorem sq_dvd_form {p t : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (h : p ^ 2 ∣ (F t + 1) * (F t + 2)) : ∃ ab ∈ forms, p ^ 2 ∣ ab.1 * t + ab.2 := by
  have small : ∀ c : ℕ, 0 < c → c ≤ 6 → p ∣ c → False := fun c hc hc6 hd => by
    have := Nat.le_of_dvd hc hd
    omega
  have hp1 : p ∣ (F t + 1) * (F t + 2) := (dvd_pow_self p two_ne_zero).trans h
  rw [family_succ, family_add_two] at h hp1
  have n12 : ¬ (p ∣ 2 * t + 1 ∧ p ∣ 3 * t + 4) := fun ⟨a, b⟩ =>
    small 5 (by norm_num) (by norm_num) (dvd_of_lin (m := 3) (n := 2) a b (by ring))
  have n13 : ¬ (p ∣ 2 * t + 1 ∧ p ∣ t + 1) := fun ⟨a, b⟩ =>
    small 1 (by norm_num) (by norm_num) (dvd_of_lin (m := 1) (n := 2) a b (by ring))
  have n14 : ¬ (p ∣ 2 * t + 1 ∧ p ∣ 6 * t + 5) := fun ⟨a, b⟩ =>
    small 2 (by norm_num) (by norm_num) (dvd_of_lin (m := 3) (n := 1) a b (by ring))
  have n23 : ¬ (p ∣ 3 * t + 4 ∧ p ∣ t + 1) := fun ⟨a, b⟩ =>
    small 1 (by norm_num) (by norm_num) (dvd_of_lin (m := 3) (n := 1) b a (by ring))
  have n24 : ¬ (p ∣ 3 * t + 4 ∧ p ∣ 6 * t + 5) := fun ⟨a, b⟩ =>
    small 3 (by norm_num) (by norm_num) (dvd_of_lin (m := 1) (n := 2) b a (by ring))
  have n34 : ¬ (p ∣ t + 1 ∧ p ∣ 6 * t + 5) := fun ⟨a, b⟩ =>
    small 1 (by norm_num) (by norm_num) (dvd_of_lin (m := 1) (n := 6) b a (by ring))
  have hmul : ∀ x y : ℕ, ¬ p ∣ x → ¬ p ∣ y → ¬ p ∣ x * y := fun x y hx hy hxy =>
    ((Nat.Prime.dvd_mul hp).1 hxy).elim hx hy
  rcases (Nat.Prime.dvd_mul hp).1 hp1 with h12 | h34
  · rcases (Nat.Prime.dvd_mul hp).1 h12 with h1 | h2
    · refine ⟨(2, 1), by simp [forms], ?_⟩
      have := sq_dvd_of_not_dvd hp h (hmul _ _ (fun x => n13 ⟨h1, x⟩) (fun x => n14 ⟨h1, x⟩))
      exact sq_dvd_of_not_dvd hp this (fun x => n12 ⟨h1, x⟩)
    · refine ⟨(3, 4), by simp [forms], ?_⟩
      have := sq_dvd_of_not_dvd hp h (hmul _ _ (fun x => n23 ⟨h2, x⟩) (fun x => n24 ⟨h2, x⟩))
      rw [mul_comm] at this
      exact sq_dvd_of_not_dvd hp this (fun x => n12 ⟨x, h2⟩)
  · rw [mul_comm] at h
    rcases (Nat.Prime.dvd_mul hp).1 h34 with h3 | h4
    · refine ⟨(1, 1), by simp [forms], ?_⟩
      have := sq_dvd_of_not_dvd hp h (hmul _ _ (fun x => n13 ⟨x, h3⟩) (fun x => n23 ⟨x, h3⟩))
      have := sq_dvd_of_not_dvd hp this (fun x => n34 ⟨h3, x⟩)
      simpa using this
    · refine ⟨(6, 5), by simp [forms], ?_⟩
      have := sq_dvd_of_not_dvd hp h (hmul _ _ (fun x => n14 ⟨x, h4⟩) (fun x => n24 ⟨x, h4⟩))
      rw [mul_comm] at this
      exact sq_dvd_of_not_dvd hp this (fun x => n34 ⟨x, h4⟩)

theorem card_le_four_sum {A : Finset ℕ} (S : Finset ℕ) (G : ℕ → ℕ × ℕ → Finset ℕ) (c : ℕ → ℝ)
    (hsub : A ⊆ S.biUnion fun p => forms.biUnion (G p))
    (hG : ∀ p ∈ S, ∀ ab ∈ forms, ((G p ab).card : ℝ) ≤ c p) :
    (A.card : ℝ) ≤ 4 * ∑ p ∈ S, c p := by
  calc (A.card : ℝ) ≤ ((S.biUnion fun p => forms.biUnion (G p)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ ≤ ∑ p ∈ S, ((forms.biUnion (G p)).card : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ p ∈ S, 4 * c p := sum_le_sum fun p hp => by
        calc ((forms.biUnion (G p)).card : ℝ)
            ≤ ((∑ ab ∈ forms, (G p ab).card : ℕ) : ℝ) := by exact_mod_cast card_biUnion_le
          _ = ∑ ab ∈ forms, ((G p ab).card : ℝ) := by push_cast; rfl
          _ ≤ ∑ ab ∈ forms, c p := sum_le_sum fun ab hab => hG p hp ab hab
          _ = 4 * c p := by rw [sum_const, card_forms]; simp
    _ = 4 * ∑ p ∈ S, c p := by rw [mul_sum]

theorem no_carry_of_lt {p t d : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hdiv : p ∣ (F t + 1) * (F t + 2)) (hpJ : p ^ (d + 1) ≤ 2 * F t)
    (hv : ((2 * F t).choose (F t)).factorization p < 2) :
    ∀ j : Fin d, 2 * (F t % p ^ ((j : ℕ) + 2)) < p ^ ((j : ℕ) + 2) := by
  intro j
  by_contra hc
  push Not at hc
  have hj : (j : ℕ) + 2 ≤ d + 1 := by have := j.isLt; omega
  have hpow : p ^ ((j : ℕ) + 2) ≤ 2 * F t := (Nat.pow_le_pow_right hp.pos hj).trans hpJ
  have c1 : p ^ 1 ≤ 2 * (F t % p ^ 1) := by
    rw [pow_one]
    rcases (Nat.Prime.dvd_mul hp).1 hdiv with h | h
    · exact carry_one_of_dvd_succ hp.two_le h
    · exact carry_one_of_dvd_add_two (by omega) h
  have h2 := two_le_factorization_choose hp (le_refl 1) (by omega : 1 < (j : ℕ) + 2) hpow c1 hc
  have hC : (2 * F t).choose (F t) ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have := (hp.pow_dvd_iff_le_factorization hC).1 h2
  omega

open Classical in
theorem cardBadFormLe {p d T : ℕ} {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hpT : p ^ (d + 1) ≤ T ^ 2) {a b : ℕ} (hab : (a, b) ∈ forms)
    (hX : ∀ t₀ S L : ℕ, ¬ p ∣ 12 * t₀ + 11 → (T : ℝ) / (7 * p) ≤ L →
      (((Ico S (S + L)).filter fun s =>
        ∀ j : Fin d, 2 * (F (t₀ + p * s) % p ^ ((j : ℕ) + 2)) < p ^ ((j : ℕ) + 2)).card : ℝ)
        ≤ ((1 / 2) ^ d + ε₁) * L) :
    ((((Icc T (2 * T)).filter fun t => p ∣ a * t + b ∧
      ((2 * F t).choose (F t)).factorization p < 2).card : ℕ) : ℝ)
      ≤ ((1 / 2) ^ d + ε₁) * ((T / p + 1 : ℕ) : ℝ) := by
  set Bad := (Icc T (2 * T)).filter fun t => p ∣ a * t + b ∧
      ((2 * F t).choose (F t)).factorization p < 2 with hBad
  have hnn : 0 ≤ ((1 / 2 : ℝ) ^ d + ε₁) * ((T / p + 1 : ℕ) : ℝ) := by positivity
  rcases Bad.eq_empty_or_nonempty with h | hne
  · rw [h]; simpa using hnn
  have ht₁ : Bad.min' hne ∈ Bad := Finset.min'_mem _ _
  have ht₁min : ∀ t ∈ Bad, Bad.min' hne ≤ t := fun t ht => Finset.min'_le _ _ ht
  generalize Bad.min' hne = t₁ at ht₁ ht₁min
  have ht₁' := (mem_filter.1 ht₁)
  have hmod : ∀ t ∈ Bad, t % p = t₁ % p := fun t ht =>
    mod_eq_of_dvd_form hp hp7 hab (mem_filter.1 ht).2.1 ht₁'.2.1
  have hmodt₀ : p ∣ a * (t₁ % p) + b := by
    have : a * (t₁ % p) + b ≡ a * t₁ + b [MOD p] := ((Nat.mod_modEq t₁ p).mul_left a).add_right b
    exact (this.dvd_iff dvd_rfl).2 ht₁'.2.1
  have hnd : ¬ p ∣ 12 * (t₁ % p) + 11 := not_dvd_twelve hp7 hab hmodt₀
  have hpos := hp.pos
  have hcard : Bad.card ≤ ((Ico (t₁ / p) (t₁ / p + (T / p + 1))).filter fun s =>
      ∀ j : Fin d, 2 * (F (t₁ % p + p * s) % p ^ ((j : ℕ) + 2)) < p ^ ((j : ℕ) + 2)).card := by
    apply Finset.card_le_card_of_injOn (fun t => t / p)
    · intro t ht
      have ht' : t ∈ Bad := ht
      have hm := hmod t ht'
      have hf := (mem_filter.1 ht').1
      have hf' := (mem_filter.1 ht').2.1
      have hf'' := (mem_filter.1 ht').2.2
      have hf1 := (mem_filter.1 ht₁).1
      rw [mem_Icc] at hf hf1
      have e1 := Nat.mod_add_div t p
      have e2 := Nat.mod_add_div t₁ p
      refine Finset.mem_coe.2 (mem_filter.2 ⟨mem_Ico.2 ⟨Nat.div_le_div_right (ht₁min t ht'), ?_⟩, ?_⟩)
      · by_contra hlt
        push Not at hlt
        have h3 := Nat.mul_le_mul_left p hlt
        rw [mul_add] at h3
        have h4 := Nat.lt_mul_div_succ T hpos
        omega
      · have e3 : t₁ % p + p * (t / p) = t := by rw [← hm]; exact e1
        rw [e3]
        refine no_carry_of_lt hp hp7 (dvd_prod_of_form hab hf') ?_ hf''
        have h5 : T ^ 2 ≤ F t := by
          unfold F
          have : T ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left hf.1 2
          omega
        omega
    · intro t ht t' ht' h
      have ht1 : t ∈ Bad := ht
      have ht2 : t' ∈ Bad := ht'
      have e1 := Nat.mod_add_div t p
      have e2 := Nat.mod_add_div t' p
      have m1 := hmod t ht1
      have m2 := hmod t' ht2
      simp only at h
      rw [h] at e1
      omega
  calc (Bad.card : ℝ) ≤ _ := Nat.cast_le.2 hcard
    _ ≤ ((1 / 2) ^ d + ε₁) * ((T / p + 1 : ℕ) : ℝ) := by
      refine hX (t₁ % p) (t₁ / p) (T / p + 1) hnd ?_
      have h1 : (T : ℝ) ≤ p * ((T / p + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.lt_mul_div_succ T hpos).le
      have hp0 : (0 : ℝ) < p := by exact_mod_cast hpos
      rw [div_le_iff₀ (by positivity)]
      nlinarith [(Nat.cast_nonneg (T / p + 1) : (0 : ℝ) ≤ ((T / p + 1 : ℕ) : ℝ))]

theorem sum_filter_seven_le (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ p ∈ S.filter (7 ≤ ·), f p ≤ ∑ p ∈ S, f p :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hf _)

theorem card_dvd_form_le {p T : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) {ab : ℕ × ℕ}
    (hab : ab ∈ forms) (h : ℕ) :
    ((Icc T (2 * T)).filter fun t => p ^ (h + 1) ∣ ab.1 * t + ab.2).card
      ≤ T / p ^ (h + 1) + 1 := by
  obtain ⟨a, b⟩ := ab
  exact card_dvd_linear_le hp h T a b (fun hd => absurd hd (not_dvd_leading hp7 hab))

open Classical in
theorem card_bad_band_le (hM : MertensSecond) {J : ℕ} (hJ : 4 ≤ J) {ε η : ℝ} (hε : 0 < ε)
    (hη : 0 < η) (hηJ : 2 / (J + 1 : ℝ) + η < 2 / J - η) :
    ∀ᶠ T : ℕ in atTop, (((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ (T : ℝ) ^ (2 / (J + 1 : ℝ) + η) < p ∧
        (p : ℝ) ≤ (T : ℝ) ^ (2 / (J : ℝ) - η) ∧ p ∣ (F t + 1) * (F t + 2) ∧
        ((2 * F t).choose (F t)).factorization p < 2).card : ℝ)
      ≤ (4 * (1 / 2) ^ (J - 1) * log ((2 / J - η) / (2 / (J + 1) + η)) + ε) * T := by
  obtain ⟨d, hd⟩ : ∃ d, d + 1 = J := ⟨J - 1, by omega⟩
  have hdJ : J - 1 = d := by omega
  rw [hdJ]
  have hJr : (4 : ℝ) ≤ J := by exact_mod_cast hJ
  have hdr : ((d + 1 : ℕ) : ℝ) = J := by rw [hd]
  have hα : 0 < 2 / (J + 1 : ℝ) + η := by positivity
  have hβ1 : 2 / (J : ℝ) - η ≤ 1 / 2 - η := by
    have : 2 / (J : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hβ2 : 2 / (J : ℝ) - η ≤ 1 := by linarith
  set α := 2 / (J + 1 : ℝ) + η with hαdef
  set β := 2 / (J : ℝ) - η with hβdef
  have hΛ : 0 < log (β / α) := Real.log_pos ((one_lt_div hα).2 hηJ)
  set Λ := log (β / α) with hΛdef
  have hε₁ : 0 < min 1 (ε / (16 * (Λ + 1))) := lt_min one_pos (by positivity)
  set ε₁ := min 1 (ε / (16 * (Λ + 1))) with hε₁def
  obtain ⟨X₀, hX₀⟩ := card_no_carry_le d hε₁ (δ₀ := 2 / (J + 1 : ℝ)) (by positivity) hη
  have hsum := sum_primes_Ioc_rpow_le hM hα hηJ hβ2 (ε := ε / 16) (by positivity)
  filter_upwards [hsum, eventually_ge_atTop ⌈X₀⌉₊, eventually_ge_atTop 1] with T hT hTX hT1
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have hXT : X₀ ≤ (T : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hTX)
  have hX := hX₀ T hXT
  set S0 := (Ioc ⌊(T : ℝ) ^ α⌋₊ ⌊(T : ℝ) ^ β⌋₊).filter Nat.Prime with hS0
  have hmem : ∀ p ∈ S0.filter (7 ≤ ·), p.Prime ∧ 7 ≤ p ∧ (T : ℝ) ^ α < p ∧ (p : ℝ) ≤ (T : ℝ) ^ β := by
    intro p hp
    simp only [hS0, mem_filter, mem_Ioc] at hp
    refine ⟨hp.1.2, hp.2, ?_, ?_⟩
    · have h1 := Nat.lt_floor_add_one ((T : ℝ) ^ α)
      have h2 : (⌊(T : ℝ) ^ α⌋₊ : ℝ) + 1 ≤ p := by exact_mod_cast hp.1.1.1
      linarith
    · exact (Nat.cast_le.2 hp.1.1.2).trans (Nat.floor_le (by positivity))
  have hbound : ∀ p ∈ S0.filter (7 ≤ ·), ∀ ab ∈ forms,
      ((((Icc T (2 * T)).filter fun t => p ∣ ab.1 * t + ab.2 ∧
        ((2 * F t).choose (F t)).factorization p < 2).card : ℕ) : ℝ)
        ≤ ((1 / 2) ^ d + ε₁) * ((T / p + 1 : ℕ) : ℝ) := by
    intro p hp ab hab
    obtain ⟨hpp, hp7, hp1, hp2⟩ := hmem p hp
    have hpd : (p : ℝ) ^ (d + 1) ≤ (T : ℝ) ^ (2 - η) := by
      calc (p : ℝ) ^ (d + 1) ≤ ((T : ℝ) ^ β) ^ (d + 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hp2 _
        _ = (T : ℝ) ^ (β * J) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hdr]
        _ ≤ (T : ℝ) ^ (2 - η) := by
            apply Real.rpow_le_rpow_of_exponent_le hTr
            have : β * J = 2 - J * η := by
              rw [hβdef]; field_simp
            rw [this]; nlinarith
    have hpT : p ^ (d + 1) ≤ T ^ 2 := by
      have : (p : ℝ) ^ (d + 1) ≤ (T : ℝ) ^ 2 := by
        refine hpd.trans ?_
        have := Real.rpow_le_rpow_of_exponent_le hTr (show (2 - η : ℝ) ≤ (2 : ℕ) by norm_num; linarith)
        simpa using this
      exact_mod_cast this
    obtain ⟨a, b⟩ := ab
    refine cardBadFormLe hε₁ hpp hp7 hpT hab ?_
    intro t₀ S L h1 h2
    refine hX p hpp ?_ ?_ hpd t₀ S L h1 h2
    · exact (Real.rpow_le_rpow_of_exponent_le hTr (by linarith)).trans hp1.le
    · exact hp2.trans (Real.rpow_le_rpow_of_exponent_le hTr hβ1)
  have hsub : ((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ (T : ℝ) ^ α < p ∧
        (p : ℝ) ≤ (T : ℝ) ^ β ∧ p ∣ (F t + 1) * (F t + 2) ∧
        ((2 * F t).choose (F t)).factorization p < 2) ⊆
      (S0.filter (7 ≤ ·)).biUnion fun p => forms.biUnion fun ab =>
        (Icc T (2 * T)).filter fun t => p ∣ ab.1 * t + ab.2 ∧
          ((2 * F t).choose (F t)).factorization p < 2 := by
    intro t ht
    simp only [mem_filter] at ht
    obtain ⟨ht, p, hp, hp7, hp1, hp2, hd1, hv⟩ := ht
    obtain ⟨ab, hab, hdab⟩ := exists_form_of_dvd hp hd1
    simp only [mem_biUnion, hS0, mem_filter, mem_Ioc]
    refine ⟨p, ⟨⟨⟨?_, ?_⟩, hp⟩, hp7⟩, ab, hab, ht, hdab, hv⟩
    · exact (Nat.floor_lt (by positivity)).2 hp1
    · exact Nat.le_floor hp2
  have key := card_le_four_sum (S0.filter (7 ≤ ·)) _ (fun p => ((1 / 2 : ℝ) ^ d + ε₁) * ((T / p + 1 : ℕ) : ℝ))
    hsub hbound
  have hS : ∑ p ∈ S0.filter (7 ≤ ·), ((1 / 2 : ℝ) ^ d + ε₁) * ((T / p + 1 : ℕ) : ℝ)
      ≤ ((1 / 2 : ℝ) ^ d + ε₁) * ((Λ + ε / 16) * T) := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (sum_filter_seven_le S0 (fun p => ((T / p + 1 : ℕ) : ℝ)) (fun _ => by positivity)).trans ?_
    exact hT
  have hc1 : (1 / 2 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hc0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ d := by positivity
  have hε1a : ε₁ ≤ 1 := min_le_left _ _
  have hε1b : ε₁ * (Λ + 1) ≤ ε / 16 := by
    have := min_le_right 1 (ε / (16 * (Λ + 1)))
    rw [← hε₁def] at this
    calc ε₁ * (Λ + 1) ≤ ε / (16 * (Λ + 1)) * (Λ + 1) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = ε / 16 := by field_simp
  have hA : ((1 / 2 : ℝ) ^ d + ε₁) * (Λ + ε / 16) ≤ (1 / 2) ^ d * Λ + 3 * ε / 16 := by
    have h1 : (1 / 2 : ℝ) ^ d * (ε / 16) ≤ ε / 16 := by nlinarith
    have h2 : ε₁ * (ε / 16) ≤ ε / 16 := by nlinarith
    nlinarith
  have hT0 : (0 : ℝ) ≤ T := by positivity
  calc _ ≤ 4 * ∑ p ∈ S0.filter (7 ≤ ·), ((1 / 2 : ℝ) ^ d + ε₁) * ((T / p + 1 : ℕ) : ℝ) := key
    _ ≤ 4 * (((1 / 2 : ℝ) ^ d + ε₁) * ((Λ + ε / 16) * T)) := by linarith
    _ = 4 * (((1 / 2 : ℝ) ^ d + ε₁) * (Λ + ε / 16)) * T := by ring
    _ ≤ 4 * ((1 / 2 : ℝ) ^ d * Λ + 3 * ε / 16) * T := by gcongr
    _ ≤ _ := by nlinarith

open Classical in
theorem card_divisible_range_le (hM : MertensSecond) {a b ε : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 1) (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, (((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ (T : ℝ) ^ a < p ∧ (p : ℝ) ≤ (T : ℝ) ^ b ∧
        p ∣ (F t + 1) * (F t + 2)).card : ℝ) ≤ (4 * log (b / a) + ε) * T := by
  have hsum := sum_primes_Ioc_rpow_le hM ha hab hb (ε := ε / 4) (by positivity)
  filter_upwards [hsum, eventually_ge_atTop 1] with T hT hT1
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  set S0 := (Ioc ⌊(T : ℝ) ^ a⌋₊ ⌊(T : ℝ) ^ b⌋₊).filter Nat.Prime with hS0
  have hsub : ((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ 7 ≤ p ∧ (T : ℝ) ^ a < p ∧ (p : ℝ) ≤ (T : ℝ) ^ b ∧
        p ∣ (F t + 1) * (F t + 2)) ⊆
      (S0.filter (7 ≤ ·)).biUnion fun p => forms.biUnion fun ab =>
        (Icc T (2 * T)).filter fun t => p ∣ ab.1 * t + ab.2 := by
    intro t ht
    simp only [mem_filter] at ht
    obtain ⟨ht, p, hp, hp7, hp1, hp2, hd1⟩ := ht
    obtain ⟨ab, hab, hdab⟩ := exists_form_of_dvd hp hd1
    simp only [mem_biUnion, hS0, mem_filter, mem_Ioc]
    refine ⟨p, ⟨⟨⟨?_, ?_⟩, hp⟩, hp7⟩, ab, hab, ht, hdab⟩
    · exact (Nat.floor_lt (by positivity)).2 hp1
    · exact Nat.le_floor hp2
  have hG : ∀ p ∈ S0.filter (7 ≤ ·), ∀ ab ∈ forms,
      ((((Icc T (2 * T)).filter fun t => p ∣ ab.1 * t + ab.2).card : ℕ) : ℝ)
        ≤ ((T / p + 1 : ℕ) : ℝ) := by
    intro p hp ab hab
    have hp' := mem_filter.1 hp
    have hpp : p.Prime := (mem_filter.1 hp'.1).2
    have := card_dvd_form_le hpp hp'.2 hab 0 (T := T)
    simp only [zero_add, pow_one] at this
    exact_mod_cast this
  have key := card_le_four_sum (S0.filter (7 ≤ ·)) _ (fun p => ((T / p + 1 : ℕ) : ℝ)) hsub hG
  have h2 := (sum_filter_seven_le S0 (fun p => ((T / p + 1 : ℕ) : ℝ)) (fun _ => by positivity)).trans hT
  have hT0 : (0 : ℝ) ≤ T := by positivity
  calc _ ≤ _ := key
    _ ≤ 4 * ((log (b / a) + ε / 4) * T) := by linarith
    _ = _ := by ring

open Classical in
theorem card_sq_dvd_le {P : ℕ} (hP : 7 ≤ P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, (((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ (F t + 1) * (F t + 2)).card : ℝ)
      ≤ (4 / P + ε) * T := by
  filter_upwards [eventually_ge_atTop 5, eventually_ge_atTop ⌈208 / ε ^ 2⌉₊] with T hT5 hTε
  have hTε' : 208 / ε ^ 2 ≤ (T : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hTε)
  set z := Nat.sqrt (13 * T) with hz
  set S := (Ioc P z).filter Nat.Prime with hS
  have hsub : ((Icc T (2 * T)).filter fun t =>
      ∃ p : ℕ, p.Prime ∧ P < p ∧ p ^ 2 ∣ (F t + 1) * (F t + 2)) ⊆
      S.biUnion fun p => forms.biUnion fun ab =>
        (Icc T (2 * T)).filter fun t => p ^ (1 + 1) ∣ ab.1 * t + ab.2 := by
    intro t ht
    simp only [mem_filter] at ht
    obtain ⟨ht, p, hp, hpP, hd1⟩ := ht
    obtain ⟨ab, hab, hdab⟩ := sq_dvd_form hp (by omega) hd1
    have htt := mem_Icc.1 ht
    have hle : ab.1 * t + ab.2 ≤ 13 * T := by
      obtain ⟨a, b⟩ := ab
      rw [mem_forms] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only <;> omega
    have hpos : 0 < ab.1 * t + ab.2 := by
      obtain ⟨a, b⟩ := ab
      rw [mem_forms] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only <;> omega
    have hp2 : p ^ 2 ≤ 13 * T := (Nat.le_of_dvd hpos hdab).trans hle
    have hpz : p ≤ z := Nat.le_sqrt'.2 hp2
    simp only [mem_biUnion, hS, mem_filter, mem_Ioc]
    exact ⟨p, ⟨⟨hpP, hpz⟩, hp⟩, ab, hab, ht, hdab⟩
  have hG : ∀ p ∈ S, ∀ ab ∈ forms,
      ((((Icc T (2 * T)).filter fun t => p ^ (1 + 1) ∣ ab.1 * t + ab.2).card : ℕ) : ℝ)
        ≤ ((T / p ^ 2 : ℕ) : ℝ) + 1 := by
    intro p hp ab hab
    have hp' := mem_filter.1 hp
    have hpp : p.Prime := hp'.2
    have hp7 : 7 ≤ p := by have := (mem_Ioc.1 hp'.1).1; omega
    have := card_dvd_form_le hpp hp7 hab 1 (T := T)
    exact_mod_cast this
  have key := card_le_four_sum S _ (fun p => ((T / p ^ 2 : ℕ) : ℝ) + 1) hsub hG
  have h1 := sum_inv_sq_primes_le P z (by omega) T
  have hcard : (S.card : ℝ) ≤ z := by
    have : S.card ≤ z := by
      calc S.card ≤ (Ioc P z).card := card_filter_le _ _
        _ ≤ z := by simp
    exact_mod_cast this
  have hz2 : (z : ℝ) ^ 2 ≤ 13 * T := by
    have : z ^ 2 ≤ 13 * T := by
      have := Nat.sqrt_le' (13 * T)
      simpa [hz] using this
    exact_mod_cast this
  have hsum : ∑ p ∈ S, (((T / p ^ 2 : ℕ) : ℝ) + 1) ≤ T / P + z := by
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
    linarith
  have hεT : 4 * (z : ℝ) ≤ ε * T := by
    by_contra hc
    push Not at hc
    have hT0 : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg _
    have h3 : ε ^ 2 * T ≥ 208 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).1 hTε'
      linarith
    nlinarith [mul_pos hε hT0]
  have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  calc _ ≤ _ := key
    _ ≤ 4 * (T / P + z) := by linarith
    _ ≤ (4 / P + ε) * T := by
      have : (4 / (P : ℝ) + ε) * T = 4 * (T / P) + ε * T := by field_simp
      rw [this]; linarith

end Proofs.Erdos727

end
