module

public import problems.erdos_0727.lean.family
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lemma 1 of the note: fixed primes

For a fixed prime `p`, almost every `t` satisfies the condition at `p`:
`#{t ∈ [T, 2T] : v_p(C(2n, n)) < 2·v_p((n+1)(n+2))} = o(T)` with `n = F(t)`.

* `carries p n L`: carries at positions `1, …, L` when adding `n + n` in base `p`.
  It depends only on `n mod p^L` (`carries_mod`) and is a lower bound for
  `v_p(C(2n, n))` if `p^L ≤ 2n` (`carries_le_factorization`).
* `tendsto_card_few_carries`: the proportion of residues `r mod p^L` with fewer than `K`
  carries tends to 0 (equation (11)). A digit `≥ ⌈p/2⌉` forces a carry, so there are
  at most `Σ_{k<K} C(L, k)·p^k·⌈p/2⌉^(L−k)` such residues.
* `card_fiber_F_le`: outside the class `p^H ∣ 12t + 11`, the fibers of `F mod p^L`
  have at most `2p^H` elements. For `p = 2, 3` this comes from
  `F(t) − F(t') = (t − t')(6t + 6t' + 11)`; for `p ≥ 5`, from `24F + 49 = (12t + 11)²`.
* `card_valuation_large_le`: the `t` with `v_p((n+1)(n+2)) > 4h` fall in at most four
  classes modulo `p^(h+1)`.
* `fixed_prime_bad_density`: Lemma 1.
-/

@[expose] public section

namespace Erdos727

open Finset Filter Topology

/-- Carries at positions `1, …, L` when adding `n + n` in base `p`. -/
def carries (p n L : ℕ) : ℕ := ((Icc 1 L).filter fun i => p ^ i ≤ 2 * (n % p ^ i)).card

theorem carries_mod (p n L : ℕ) : carries p (n % p ^ L) L = carries p n L := by
  unfold carries
  congr 1
  apply Finset.filter_congr
  intro i hi
  rw [Finset.mem_Icc] at hi
  rw [Nat.mod_mod_of_dvd n (pow_dvd_pow p hi.2)]

theorem carries_le_factorization {p n L : ℕ} (hp : p.Prime) (hL : p ^ L ≤ 2 * n) :
    carries p n L ≤ ((2 * n).choose n).factorization p := by
  rw [Nat.factorization_choose hp (show n ≤ 2 * n by omega) (Nat.lt_succ_self _)]
  have hLlog : L ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hL
  unfold carries
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Icc] at hx
  simp only [Finset.mem_filter, Finset.mem_Ico, show 2 * n - n = n by omega]
  exact ⟨⟨hx.1.1, by omega⟩, by omega⟩

theorem carries_succ_ge (p r L : ℕ) (h : p ^ (L + 1) ≤ 2 * (r % p ^ (L + 1))) :
    carries p r L + 1 ≤ carries p r (L + 1) := by
  unfold carries
  have hsub : insert (L + 1) ((Icc 1 L).filter fun i => p ^ i ≤ 2 * (r % p ^ i))
      ⊆ (Icc 1 (L + 1)).filter fun i => p ^ i ≤ 2 * (r % p ^ i) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    rcases hx with rfl | ⟨⟨h1, h2⟩, h3⟩
    · exact ⟨⟨by omega, le_rfl⟩, h⟩
    · exact ⟨⟨h1, by omega⟩, h3⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simp)] at this
  exact this

theorem carries_le_succ (p r L : ℕ) : carries p r L ≤ carries p r (L + 1) := by
  unfold carries
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
  exact ⟨⟨hx.1.1, by omega⟩, hx.2⟩

theorem card_few_carries_le {p : ℕ} (hp : 2 ≤ p) (L : ℕ) :
    ∀ K, ((range (p ^ L)).filter fun r => carries p r L < K).card
      ≤ (L + 1) ^ K * p ^ K * ((p + 1) / 2) ^ L := by
  induction L with
  | zero =>
    intro K
    have : ((range (p ^ 0)).filter fun r => carries p r 0 < K).card ≤ 1 := by
      calc _ ≤ (range (p ^ 0)).card := Finset.card_filter_le _ _
        _ = 1 := by simp
    refine this.trans ?_
    simp only [zero_add, one_pow, pow_zero, mul_one, one_mul]
    exact Nat.one_le_pow _ _ (by omega)
  | succ L ih =>
    intro K
    cases K with
    | zero => simp
    | succ K =>
      set c := (p + 1) / 2 with hc
      have hc1 : 1 ≤ c := by omega
      have hcp : p ≤ 2 * c := by omega
      have hcp' : c ≤ p := by omega
      set B1 := (range (p ^ L)).filter fun r => carries p r L < K + 1
      set B0 := (range (p ^ L)).filter fun r => carries p r L < K
      have hsplit : ((range (p ^ (L + 1))).filter fun r => carries p r (L + 1) < K + 1)
          ⊆ ((range c ×ˢ B1).image (fun x => x.2 + p ^ L * x.1)) ∪
            ((Ico c p ×ˢ B0).image (fun x => x.2 + p ^ L * x.1)) := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        obtain ⟨hr1, hr2⟩ := hr
        have hpL : 0 < p ^ L := pow_pos (by omega) _
        have hdiv : r / p ^ L < p := by
          rw [Nat.div_lt_iff_lt_mul hpL]; rw [pow_succ] at hr1; linarith
        have hmod : r % p ^ L < p ^ L := Nat.mod_lt _ hpL
        have hrec : r % p ^ L + p ^ L * (r / p ^ L) = r := Nat.mod_add_div r (p ^ L)
        have hcm : carries p (r % p ^ L) L = carries p r L := carries_mod p r L
        have hle := carries_le_succ p r L
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
          Finset.mem_Ico, Finset.mem_filter, Prod.exists, B0, B1]
        by_cases hd : r / p ^ L < c
        · left
          exact ⟨r / p ^ L, r % p ^ L, ⟨hd, hmod, by omega⟩, hrec⟩
        · right
          refine ⟨r / p ^ L, r % p ^ L, ⟨⟨by omega, hdiv⟩, hmod, ?_⟩, hrec⟩
          have h2 : p ^ (L + 1) ≤ 2 * (r % p ^ (L + 1)) := by
            rw [Nat.mod_eq_of_lt hr1, pow_succ]
            have : p ^ L * c ≤ r := by
              calc p ^ L * c ≤ p ^ L * (r / p ^ L) := Nat.mul_le_mul_left _ (by omega)
                _ ≤ r := Nat.mul_div_le _ _
            calc p ^ L * p ≤ p ^ L * (2 * c) := Nat.mul_le_mul_left _ hcp
              _ ≤ 2 * r := by linarith
          have := carries_succ_ge p r L h2
          omega
      have c1 : ((range c ×ˢ B1).image (fun x => x.2 + p ^ L * x.1)).card ≤ c * B1.card :=
        (Finset.card_image_le).trans (by simp)
      have c2 : ((Ico c p ×ˢ B0).image (fun x => x.2 + p ^ L * x.1)).card
          ≤ (p - c) * B0.card :=
        (Finset.card_image_le).trans (by simp)
      have i1 := ih (K + 1)
      have i0 := ih K
      have hcard := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
      set a := L + 1 with ha
      have key : a ^ (K + 1) + a ^ K ≤ (a + 1) ^ (K + 1) := by
        have : a ^ K ≤ (a + 1) ^ K := Nat.pow_le_pow_left (by omega) _
        calc a ^ (K + 1) + a ^ K ≤ a * (a + 1) ^ K + (a + 1) ^ K := by
              rw [pow_succ]; nlinarith
          _ = (a + 1) ^ (K + 1) := by ring
      have hpc : p - c ≤ p * c := by
        calc p - c ≤ p := Nat.sub_le _ _
          _ ≤ p * c := Nat.le_mul_of_pos_right _ hc1
      have hX : 0 ≤ p ^ K * c ^ L := Nat.zero_le _
      calc _ ≤ c * B1.card + (p - c) * B0.card := hcard.trans (Nat.add_le_add c1 c2)
        _ ≤ c * (a ^ (K + 1) * p ^ (K + 1) * c ^ L) + p * c * (a ^ K * p ^ K * c ^ L) :=
            Nat.add_le_add (Nat.mul_le_mul_left _ i1) (Nat.mul_le_mul hpc i0)
        _ = (a ^ (K + 1) + a ^ K) * (p ^ (K + 1) * c ^ (L + 1)) := by ring
        _ ≤ (a + 1) ^ (K + 1) * (p ^ (K + 1) * c ^ (L + 1)) := Nat.mul_le_mul_right _ key
        _ = (L + 1 + 1) ^ (K + 1) * p ^ (K + 1) * c ^ (L + 1) := by ring

theorem tendsto_card_few_carries {p : ℕ} (hp : p.Prime) (K : ℕ) :
    Tendsto (fun L => (((range (p ^ L)).filter fun r => carries p r L < K).card : ℝ) / p ^ L)
      atTop (𝓝 0) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set r : ℝ := (((p + 1) / 2 : ℕ) : ℝ) / p with hr
  have hc1 : 1 ≤ (p + 1) / 2 := by omega
  have hc2 : (p + 1) / 2 < p := by omega
  have hr0 : 0 < r := by
    rw [hr]; apply div_pos _ hpR; exact_mod_cast hc1
  have hr1 : r < 1 := by
    rw [hr, div_lt_one hpR]; exact_mod_cast hc2
  have g : Tendsto (fun L : ℕ => ((L : ℝ) + 1) ^ K * r ^ (L + 1)) atTop (𝓝 0) := by
    have := (tendsto_add_atTop_iff_nat 1).2
      (tendsto_pow_const_mul_const_pow_of_abs_lt_one K (r := r) (by rw [abs_of_pos hr0]; exact hr1))
    simpa using this
  have g2 := g.const_mul ((p : ℝ) ^ K / r)
  rw [mul_zero] at g2
  refine squeeze_zero (fun L => by positivity) (fun L => ?_) g2
  have hb := card_few_carries_le hp2 L K
  have hb' : ((((range (p ^ L)).filter fun r => carries p r L < K).card : ℕ) : ℝ)
      ≤ ((L : ℝ) + 1) ^ K * (p : ℝ) ^ K * (((p + 1) / 2 : ℕ) : ℝ) ^ L := by
    exact_mod_cast hb
  have hpL : (0 : ℝ) < (p : ℝ) ^ L := by positivity
  rw [div_le_iff₀ hpL]
  refine hb'.trans (le_of_eq ?_)
  have hcr : (((p + 1) / 2 : ℕ) : ℝ) = r * p := by rw [hr]; field_simp
  rw [hcr, mul_pow, pow_succ]
  field_simp

theorem card_le_of_modEq_range {S : Finset ℕ} {q m : ℕ} (_hq : 0 < q) (hS : S ⊆ range (q * m))
    (h : ∀ t ∈ S, ∀ t' ∈ S, t ≡ t' [MOD q]) : S.card ≤ m := by
  have := Finset.card_le_card_of_injOn (fun t => t / q) (s := S) (t := range m)
    (by
      intro t ht
      have := Finset.mem_range.1 (hS ht)
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.div_lt_of_lt_mul (by linarith))
    (by
      intro t ht t' ht' he
      have hm : t % q = t' % q := h t ht t' ht'
      have e1 := Nat.div_add_mod t q
      have e2 := Nat.div_add_mod t' q
      simp only at he
      rw [he, hm] at e1
      omega)
  simpa using this

theorem sq_modEq_cases {p L : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {y y' : ℕ} (hy : y ≠ 0)
    (hd : ((p ^ L : ℕ) : ℤ) ∣ (y : ℤ) ^ 2 - (y' : ℤ) ^ 2) :
    y ≡ y' [MOD p ^ (L - y.factorization p)] ∨ p ^ (L - y.factorization p) ∣ y + y' := by
  set s := y.factorization p with hs
  by_cases hA : (y : ℤ) - y' = 0
  · left
    have : y = y' := by omega
    rw [this]
  have hB : (y : ℤ) + y' ≠ 0 := by omega
  have hAB : ((p ^ L : ℕ) : ℤ) ∣ ((y : ℤ) - y') * ((y : ℤ) + y') := by
    rw [show ((y : ℤ) - y') * ((y : ℤ) + y') = (y : ℤ) ^ 2 - (y' : ℤ) ^ 2 by ring]; exact hd
  have hAB' : p ^ L ∣ ((y : ℤ) - y').natAbs * ((y : ℤ) + y').natAbs := by
    rw [← Int.natAbs_mul]; exact Int.natCast_dvd.1 hAB
  have hA0 : ((y : ℤ) - y').natAbs ≠ 0 := by omega
  have hB0 : ((y : ℤ) + y').natAbs ≠ 0 := by omega
  have hfac := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hA0 hB0)).1 hAB'
  rw [Nat.factorization_mul hA0 hB0, Finsupp.add_apply] at hfac
  set fA := ((y : ℤ) - y').natAbs.factorization p with hfA
  set fB := ((y : ℤ) + y').natAbs.factorization p with hfB
  have hmin : fA ≤ s ∨ fB ≤ s := by
    by_contra hcon
    push Not at hcon
    have d1 : p ^ (s + 1) ∣ ((y : ℤ) - y').natAbs :=
      (hp.pow_dvd_iff_le_factorization hA0).2 (by omega)
    have d2 : p ^ (s + 1) ∣ ((y : ℤ) + y').natAbs :=
      (hp.pow_dvd_iff_le_factorization hB0).2 (by omega)
    have e1 : ((p ^ (s + 1) : ℕ) : ℤ) ∣ (y : ℤ) - y' := Int.natCast_dvd.2 d1
    have e2 : ((p ^ (s + 1) : ℕ) : ℤ) ∣ (y : ℤ) + y' := Int.natCast_dvd.2 d2
    have e3 : ((p ^ (s + 1) : ℕ) : ℤ) ∣ (y : ℤ) * 2 := by
      have := dvd_add e1 e2
      rwa [show (y : ℤ) - y' + ((y : ℤ) + y') = y * 2 by ring] at this
    have hcop : IsCoprime ((p ^ (s + 1) : ℕ) : ℤ) 2 := by
      have : Nat.Coprime (p ^ (s + 1)) 2 :=
        Nat.Coprime.pow_left _ ((Nat.coprime_primes hp Nat.prime_two).2 hp2)
      exact_mod_cast Nat.isCoprime_iff_coprime.2 this
    have e4 := hcop.dvd_of_dvd_mul_right e3
    have e5 : p ^ (s + 1) ∣ y := by exact_mod_cast e4
    have := (hp.pow_dvd_iff_le_factorization hy).1 e5
    omega
  rcases hmin with h | h
  · right
    have : p ^ (L - s) ∣ ((y : ℤ) + y').natAbs :=
      (hp.pow_dvd_iff_le_factorization hB0).2 (by omega)
    have := Int.natCast_dvd.2 this
    exact_mod_cast this
  · left
    have : p ^ (L - s) ∣ ((y : ℤ) - y').natAbs :=
      (hp.pow_dvd_iff_le_factorization hA0).2 (by omega)
    have h1 := Int.natCast_dvd.2 this
    rw [Nat.modEq_iff_dvd]
    have := (dvd_neg.2 h1)
    simpa using this

theorem modEq_of_affine {p M t t' : ℕ} (hc : Nat.Coprime p 12)
    (h : 12 * t + 11 ≡ 12 * t' + 11 [MOD p ^ M]) : t ≡ t' [MOD p ^ M] := by
  have h1 : 12 * t ≡ 12 * t' [MOD p ^ M] := Nat.ModEq.add_right_cancel' 11 h
  exact Nat.ModEq.cancel_left_of_coprime (c := 12) (by simpa [Nat.gcd_comm] using hc.pow_left M) h1

theorem fiber_F_small {p : ℕ} (hp : p.Prime) (h23 : p = 2 ∨ p = 3) {L : ℕ} {t t' : ℕ}
    (ht : t < p ^ L) (ht' : t' < p ^ L) (h : F t % p ^ L = F t' % p ^ L) : t = t' := by
  have hm : F t ≡ F t' [MOD p ^ L] := h
  have hd := (Nat.modEq_iff_dvd.1 hm)
  have hnd : ¬ p ∣ 6 * t + 6 * t' + 11 := by rcases h23 with rfl | rfl <;> omega
  have hcop : IsCoprime ((p ^ L : ℕ) : ℤ) ((6 * t + 6 * t' + 11 : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.2 (((Nat.Prime.coprime_iff_not_dvd hp).2 hnd).pow_left L)
  have hfac : ((F t' : ℤ) - F t) = ((t' : ℤ) - t) * ((6 * t + 6 * t' + 11 : ℕ) : ℤ) := by
    unfold F; push_cast; ring
  rw [hfac] at hd
  have h2 := hcop.dvd_of_dvd_mul_right hd
  have h3 : ((t' : ℤ) - t) = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd h2
    rw [abs_lt]
    have : ((t : ℤ)) < ((p ^ L : ℕ) : ℤ) := by exact_mod_cast ht
    have : ((t' : ℤ)) < ((p ^ L : ℕ) : ℤ) := by exact_mod_cast ht'
    constructor <;> omega
  omega

theorem coprime_twelve {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) : Nat.Coprime p 12 := by
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro hd
  have hle := Nat.le_of_dvd (by norm_num) hd
  have := hp.two_le
  interval_cases p <;> first | omega | (exact absurd hp (by decide))

theorem card_fiber_F_le {p : ℕ} (hp : p.Prime) {H L : ℕ} (hHL : 2 * H ≤ L) (z : ℕ) :
    ((range (p ^ L)).filter fun t => ¬ p ^ H ∣ 12 * t + 11 ∧ F t % p ^ L = z % p ^ L).card
      ≤ 2 * p ^ H := by
  have _ := hHL
  by_cases h23 : p = 2 ∨ p = 3
  · have h1 : ((range (p ^ L)).filter fun t => ¬ p ^ H ∣ 12 * t + 11 ∧ F t % p ^ L = z % p ^ L).card
        ≤ 1 := by
      apply Finset.card_le_one.2
      intro t ht t' ht'
      simp only [Finset.mem_filter, Finset.mem_range] at ht ht'
      exact fiber_F_small hp h23 ht.1 ht'.1 (ht.2.2.trans ht'.2.2.symm)
    exact h1.trans (by have := Nat.one_le_pow H p hp.pos; omega)
  push Not at h23
  obtain ⟨hp2, hp3⟩ := h23
  have hc12 := coprime_twelve hp hp2 hp3
  set S := (range (p ^ L)).filter fun t => ¬ p ^ H ∣ 12 * t + 11 ∧ F t % p ^ L = z % p ^ L
    with hS
  rcases S.eq_empty_or_nonempty with he | ⟨t0, ht0⟩
  · rw [he]; simp
  have ht0' := ht0
  simp only [hS, Finset.mem_filter, Finset.mem_range] at ht0'
  set y0 := 12 * t0 + 11 with hy0
  set s := y0.factorization p with hs
  have hy0ne : y0 ≠ 0 := by omega
  have hsH : s < H := by
    by_contra hcon
    exact ht0'.2.1 ((hp.pow_dvd_iff_le_factorization hy0ne).2 (by omega))
  have hsL : s ≤ L := by omega
  have hq : p ^ L = p ^ (L - s) * p ^ s := by rw [← pow_add]; congr 1; omega
  have hqpos : 0 < p ^ (L - s) := pow_pos hp.pos _
  have hsub : S ⊆ (S.filter fun t => 12 * t + 11 ≡ y0 [MOD p ^ (L - s)]) ∪
      (S.filter fun t => p ^ (L - s) ∣ (12 * t + 11) + y0) := by
    intro t ht
    have ht' := ht
    simp only [hS, Finset.mem_filter, Finset.mem_range] at ht'
    have hm : F t0 ≡ F t [MOD p ^ L] := by
      show F t0 % p ^ L = F t % p ^ L
      rw [ht0'.2.2, ht'.2.2]
    have hdiv := Nat.modEq_iff_dvd.1 hm
    have hd : ((p ^ L : ℕ) : ℤ) ∣ (y0 : ℤ) ^ 2 - ((12 * t + 11 : ℕ) : ℤ) ^ 2 := by
      have : (y0 : ℤ) ^ 2 - ((12 * t + 11 : ℕ) : ℤ) ^ 2 = (-24) * ((F t : ℤ) - F t0) := by
        rw [hy0]; unfold F; push_cast; ring
      rw [this]; exact Dvd.dvd.mul_left hdiv _
    have := sq_modEq_cases hp hp2 hy0ne hd
    simp only [Finset.mem_union, Finset.mem_filter]
    rcases this with h | h
    · exact Or.inl ⟨ht, h.symm⟩
    · exact Or.inr ⟨ht, by rwa [add_comm]⟩
  have hSsub : ∀ A : Finset ℕ, A ⊆ S → A ⊆ range (p ^ (L - s) * p ^ s) := by
    intro A hA x hx
    have := hA hx
    rw [← hq]
    simp only [hS, Finset.mem_filter] at this
    exact this.1
  have c1 : (S.filter fun t => 12 * t + 11 ≡ y0 [MOD p ^ (L - s)]).card ≤ p ^ s := by
    apply card_le_of_modEq_range hqpos (hSsub _ (Finset.filter_subset _ _))
    intro t ht t' ht'
    simp only [Finset.mem_filter] at ht ht'
    exact modEq_of_affine hc12 (ht.2.trans ht'.2.symm)
  have c2 : (S.filter fun t => p ^ (L - s) ∣ (12 * t + 11) + y0).card ≤ p ^ s := by
    apply card_le_of_modEq_range hqpos (hSsub _ (Finset.filter_subset _ _))
    intro t ht t' ht'
    simp only [Finset.mem_filter] at ht ht'
    apply modEq_of_affine hc12
    have e1 : (12 * t + 11) + y0 ≡ 0 [MOD p ^ (L - s)] := (Nat.modEq_zero_iff_dvd).2 ht.2
    have e2 : (12 * t' + 11) + y0 ≡ 0 [MOD p ^ (L - s)] := (Nat.modEq_zero_iff_dvd).2 ht'.2
    exact Nat.ModEq.add_right_cancel' y0 (e1.trans e2.symm)
  have hps : p ^ s ≤ p ^ H := Nat.pow_le_pow_right hp.pos hsH.le
  calc S.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ p ^ s + p ^ s := Nat.add_le_add c1 c2
    _ ≤ 2 * p ^ H := by omega

theorem card_le_of_modEq {S : Finset ℕ} {T q : ℕ} (_hq : 0 < q) (hS : S ⊆ Icc T (2 * T))
    (h : ∀ t ∈ S, ∀ t' ∈ S, t ≡ t' [MOD q]) : S.card ≤ T / q + 1 := by
  have := Finset.card_le_card_of_injOn (fun t => (t - T) / q) (s := S) (t := range (T / q + 1))
    (by
      intro t ht
      have := hS ht
      simp only [Finset.mem_Icc] at this
      simp only [Finset.coe_range, Set.mem_Iio]
      have : (t - T) / q ≤ T / q := Nat.div_le_div_right (by omega)
      omega)
    (by
      intro t ht t' ht' he
      have h1 := hS ht
      have h2 := hS ht'
      simp only [Finset.mem_Icc, Finset.mem_coe] at h1 h2 ht ht'
      have hm := h t ht t' ht'
      simp only at he
      have hu : (t - T) ≡ (t' - T) [MOD q] := by
        have : T + (t - T) ≡ T + (t' - T) [MOD q] := by
          rw [Nat.add_sub_cancel' h1.1, Nat.add_sub_cancel' h2.1]; exact hm
        exact Nat.ModEq.add_left_cancel' T this
      have e1 := Nat.div_add_mod (t - T) q
      have e2 := Nat.div_add_mod (t' - T) q
      have : (t - T) % q = (t' - T) % q := hu
      rw [he, this] at e1
      omega)
  simpa using this

theorem card_dvd_linear_le {p : ℕ} (hp : p.Prime) (h T a b : ℕ) (hab : p ∣ a → ¬ p ∣ b) :
    ((Icc T (2 * T)).filter fun t => p ^ (h + 1) ∣ a * t + b).card
      ≤ T / p ^ (h + 1) + 1 := by
  have hq : 0 < p ^ (h + 1) := pow_pos hp.pos _
  by_cases hpa : p ∣ a
  · have : (Icc T (2 * T)).filter (fun t => p ^ (h + 1) ∣ a * t + b) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro t _ hd
      have h1 : p ∣ a * t + b := (dvd_pow_self p (Nat.succ_ne_zero h)).trans hd
      exact hab hpa ((Nat.dvd_add_right (hpa.mul_right t)).1 h1)
    rw [this]; simp
  · apply card_le_of_modEq hq (Finset.filter_subset _ _)
    intro t ht t' ht'
    simp only [Finset.mem_filter] at ht ht'
    have hc : Nat.Coprime (p ^ (h + 1)) a :=
      Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpa)
    apply Nat.ModEq.cancel_left_of_coprime (c := a) hc
    have e1 : a * t + b ≡ 0 [MOD p ^ (h + 1)] := (Nat.modEq_zero_iff_dvd).2 ht.2
    have e2 : a * t' + b ≡ 0 [MOD p ^ (h + 1)] := (Nat.modEq_zero_iff_dvd).2 ht'.2
    exact Nat.ModEq.add_right_cancel' b (e1.trans e2.symm)

theorem card_valuation_large_le {p : ℕ} (hp : p.Prime) (h T : ℕ) :
    (((Icc T (2 * T)).filter fun t => 4 * h < ((F t + 1) * (F t + 2)).factorization p).card : ℝ)
      ≤ 4 * ((T + 1) / p ^ (h + 1) + 1) := by
  have hsub : (Icc T (2 * T)).filter (fun t => 4 * h < ((F t + 1) * (F t + 2)).factorization p)
      ⊆ (((Icc T (2 * T)).filter fun t => p ^ (h + 1) ∣ 2 * t + 1) ∪
          ((Icc T (2 * T)).filter fun t => p ^ (h + 1) ∣ 3 * t + 4)) ∪
        (((Icc T (2 * T)).filter fun t => p ^ (h + 1) ∣ 1 * t + 1) ∪
          ((Icc T (2 * T)).filter fun t => p ^ (h + 1) ∣ 6 * t + 5)) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_union] at ht ⊢
    obtain ⟨hI, hv⟩ := ht
    rw [family_succ, family_add_two,
      show (2 * t + 1) * (3 * t + 4) * ((t + 1) * (6 * t + 5))
        = ((2 * t + 1) * (3 * t + 4)) * ((t + 1) * (6 * t + 5)) from rfl,
      Nat.factorization_mul (by positivity) (by positivity),
      Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)] at hv
    simp only [Finsupp.add_apply] at hv
    by_contra hcon
    push Not at hcon
    have key : ∀ x : ℕ, x ≠ 0 → ¬ p ^ (h + 1) ∣ x → x.factorization p ≤ h := by
      intro x hx hd
      by_contra hlt
      exact hd ((hp.pow_dvd_iff_le_factorization hx).2 (by omega))
    have a1 := key (2 * t + 1) (by omega) (fun hd => (hcon.1.1 hI) hd)
    have a2 := key (3 * t + 4) (by omega) (fun hd => (hcon.1.2 hI) hd)
    have a3 := key (t + 1) (by omega) (fun hd => (hcon.2.1 hI) (by simpa using hd))
    have a4 := key (6 * t + 5) (by omega) (fun hd => (hcon.2.2 hI) hd)
    omega
  have hc := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _)
      (Finset.card_union_le _ _)))
  have b1 := card_dvd_linear_le hp h T 2 1 (by
    intro h2 _; have := (Nat.le_of_dvd (by norm_num) h2); have := hp.two_le
    have : p = 2 := by omega
    subst this; omega)
  have b2 := card_dvd_linear_le hp h T 3 4 (by
    intro h3 h4
    have := (Nat.le_of_dvd (by norm_num) h3); have := hp.two_le
    have : p = 2 ∨ p = 3 := by omega
    rcases this with rfl | rfl <;> omega)
  have b3 := card_dvd_linear_le hp h T 1 1 (by
    intro h1 _; exact hp.one_lt.ne' (Nat.dvd_one.1 h1))
  have b4 := card_dvd_linear_le hp h T 6 5 (by
    intro h6 h5
    have := (Nat.le_of_dvd (by norm_num) h5); have := hp.two_le
    have h6' := (Nat.le_of_dvd (by norm_num) h6)
    interval_cases p <;> omega)
  have hT : (T : ℝ) / p ^ (h + 1) ≤ (T + 1) / p ^ (h + 1) := by
    gcongr; linarith
  have hcast : ((T / p ^ (h + 1) : ℕ) : ℝ) ≤ (T : ℝ) / p ^ (h + 1) := by
    exact_mod_cast Nat.cast_div_le
  have hc' : (_ : ℝ) ≤ _ := Nat.cast_le.2 hc
  push_cast at hc'
  have c1 : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 b1
  have c2 : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 b2
  have c3 : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 b3
  have c4 : ((_ : ℕ) : ℝ) ≤ _ := Nat.cast_le.2 b4
  push_cast at c1 c2 c3 c4
  linarith

theorem card_Icc_filter_mod_le {q : ℕ} (hq : 0 < q) (T : ℕ) (R : Finset ℕ) :
    ((Icc T (2 * T)).filter fun t => t % q ∈ R).card ≤ R.card * (T / q + 1) := by
  have hsub : (Icc T (2 * T)).filter (fun t => t % q ∈ R)
      ⊆ R.biUnion (fun r => (Icc T (2 * T)).filter fun t => t % q = r) := by
    intro t ht
    simp only [Finset.mem_filter, Finset.mem_biUnion] at ht ⊢
    exact ⟨t % q, ht.2, ht.1, rfl⟩
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ R, ((Icc T (2 * T)).filter fun t => t % q = r).card := Finset.card_biUnion_le
    _ ≤ ∑ r ∈ R, (T / q + 1) := Finset.sum_le_sum (fun r _ =>
        card_le_of_modEq hq (Finset.filter_subset _ _) (fun t ht t' ht' => by
          simp only [Finset.mem_filter] at ht ht'
          exact ht.2.trans ht'.2.symm))
    _ = R.card * (T / q + 1) := by simp

theorem card_R1_le {p : ℕ} (hp : p.Prime) {H L : ℕ} (hH : 1 ≤ H) (hHL : H ≤ L) :
    ((range (p ^ L)).filter fun r => p ^ H ∣ 12 * r + 11).card ≤ p ^ (L - H) := by
  by_cases h23 : p = 2 ∨ p = 3
  · have : (range (p ^ L)).filter (fun r => p ^ H ∣ 12 * r + 11) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro r _ hd
      have h1 : p ∣ 12 * r + 11 := (dvd_pow_self p (by omega)).trans hd
      rcases h23 with rfl | rfl <;> omega
    rw [this]; simp
  · push Not at h23
    have hc12 := coprime_twelve hp h23.1 h23.2
    have hq : p ^ L = p ^ H * p ^ (L - H) := by rw [← pow_add]; congr 1; omega
    apply card_le_of_modEq_range (pow_pos hp.pos H)
    · intro x hx
      rw [← hq]; exact (Finset.mem_filter.1 hx).1
    · intro t ht t' ht'
      simp only [Finset.mem_filter] at ht ht'
      apply modEq_of_affine hc12
      have e1 : 12 * t + 11 ≡ 0 [MOD p ^ H] := (Nat.modEq_zero_iff_dvd).2 ht.2
      have e2 : 12 * t' + 11 ≡ 0 [MOD p ^ H] := (Nat.modEq_zero_iff_dvd).2 ht'.2
      exact e1.trans e2.symm

theorem card_R2_le {p : ℕ} (hp : p.Prime) {H L : ℕ} (hHL : 2 * H ≤ L) (S0 : Finset ℕ) :
    (S0.biUnion fun z => (range (p ^ L)).filter fun r =>
      ¬ p ^ H ∣ 12 * r + 11 ∧ F r % p ^ L = z % p ^ L).card ≤ S0.card * (2 * p ^ H) := by
  refine Finset.card_biUnion_le.trans ?_
  have := Finset.sum_le_card_nsmul S0 (fun z => ((range (p ^ L)).filter fun r =>
      ¬ p ^ H ∣ 12 * r + 11 ∧ F r % p ^ L = z % p ^ L).card) (2 * p ^ H)
    (fun z _ => card_fiber_F_le hp hHL z)
  simpa using this

theorem bad_subset {p : ℕ} (hp : p.Prime) (h H L T : ℕ) (hT : p ^ L ≤ T) :
    ((Icc T (2 * T)).filter fun t =>
      ((2 * F t).choose (F t)).factorization p < 2 * ((F t + 1) * (F t + 2)).factorization p)
    ⊆ ((Icc T (2 * T)).filter fun t => 4 * h < ((F t + 1) * (F t + 2)).factorization p) ∪
      ((Icc T (2 * T)).filter fun t => t % p ^ L ∈
        ((range (p ^ L)).filter fun r => p ^ H ∣ 12 * r + 11) ∪
        (((range (p ^ L)).filter fun z => carries p z L < 8 * h).biUnion fun z =>
          (range (p ^ L)).filter fun r => ¬ p ^ H ∣ 12 * r + 11 ∧ F r % p ^ L = z % p ^ L)) := by
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at ht ⊢
  obtain ⟨hI, hv⟩ := ht
  by_cases h4 : 4 * h < ((F t + 1) * (F t + 2)).factorization p
  · exact Or.inl ⟨hI, h4⟩
  right
  refine ⟨hI, ?_⟩
  have hpL : 0 < p ^ L := pow_pos hp.pos _
  have hr : t % p ^ L < p ^ L := Nat.mod_lt _ hpL
  by_cases hd : p ^ H ∣ 12 * (t % p ^ L) + 11
  · left
    simp only [Finset.mem_range]
    exact ⟨hr, hd⟩
  · right
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
    have hFt : p ^ L ≤ 2 * F t := by unfold F; nlinarith [hI.1]
    have hcar := carries_le_factorization hp hFt
    refine ⟨F t % p ^ L, ⟨Nat.mod_lt _ hpL, ?_⟩, hr, hd, ?_⟩
    · rw [carries_mod]; omega
    · have hm : t % p ^ L ≡ t [MOD p ^ L] := Nat.mod_modEq _ _
      have : F (t % p ^ L) ≡ F t [MOD p ^ L] := by
        unfold F
        exact (((hm.pow 2).mul_left 6).add (hm.mul_left 11)).add_right 3
      rw [this, Nat.mod_mod]

theorem fixed_prime_bad_density {p : ℕ} (hp : p.Prime) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, (((Icc T (2 * T)).filter fun t =>
      ((2 * F t).choose (F t)).factorization p < 2 * ((F t + 1) * (F t + 2)).factorization p).card
        : ℝ) ≤ ε * T := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hpos : (0 : ℝ) < p := by linarith
  obtain ⟨n1, hn1⟩ := pow_unbounded_of_one_lt (32 / ε) hpR
  have hh : 32 / ε < (p : ℝ) ^ (n1 + 1) :=
    lt_of_lt_of_le hn1 (pow_le_pow_right₀ hpR.le (by omega))
  obtain ⟨n2, hn2⟩ := pow_unbounded_of_one_lt (8 / ε) hpR
  have hH : 8 / ε < (p : ℝ) ^ (n2 + 1) :=
    lt_of_lt_of_le hn2 (pow_le_pow_right₀ hpR.le (by omega))
  have hpH : (0 : ℝ) < (p : ℝ) ^ (n2 + 1) := by positivity
  have ht := tendsto_card_few_carries hp (8 * n1)
  have hev := ht.eventually_lt_const (show (0 : ℝ) < ε / (16 * (p : ℝ) ^ (n2 + 1)) by
    positivity)
  obtain ⟨L, hL1, hL2⟩ := (hev.and (eventually_ge_atTop (2 * (n2 + 1)))).exists
  set S0 := (range (p ^ L)).filter fun z => carries p z L < 8 * n1 with hS0
  set Cres : ℝ := (p : ℝ) ^ (L - (n2 + 1)) + (S0.card : ℝ) * (2 * (p : ℝ) ^ (n2 + 1)) with hCres
  have hCres0 : 0 ≤ Cres := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (ε / 8 + 4 + Cres) / ε)
  rw [eventually_atTop]
  refine ⟨max N (p ^ L), fun T hT => ?_⟩
  have hTN : (N : ℝ) ≤ T := by exact_mod_cast (le_max_left _ _).trans hT
  have hTL : p ^ L ≤ T := (le_max_right _ _).trans hT
  have hpL : 0 < p ^ L := pow_pos hp.pos _
  have hQ : (0 : ℝ) < (p : ℝ) ^ L := by positivity
  -- natural-number count
  have hsub := bad_subset hp n1 (n2 + 1) L T hTL
  have hC := card_Icc_filter_mod_le hpL T
    (((range (p ^ L)).filter fun r => p ^ (n2 + 1) ∣ 12 * r + 11) ∪
      (S0.biUnion fun z => (range (p ^ L)).filter fun r =>
        ¬ p ^ (n2 + 1) ∣ 12 * r + 11 ∧ F r % p ^ L = z % p ^ L))
  have hR1 := card_R1_le hp (show 1 ≤ n2 + 1 by omega) (show n2 + 1 ≤ L by omega)
  have hR2 := card_R2_le hp (show 2 * (n2 + 1) ≤ L by omega) S0
  have hU := Finset.card_union_le ((range (p ^ L)).filter fun r => p ^ (n2 + 1) ∣ 12 * r + 11)
    (S0.biUnion fun z => (range (p ^ L)).filter fun r =>
        ¬ p ^ (n2 + 1) ∣ 12 * r + 11 ∧ F r % p ^ L = z % p ^ L)
  have hnat : ((Icc T (2 * T)).filter fun t =>
      ((2 * F t).choose (F t)).factorization p < 2 * ((F t + 1) * (F t + 2)).factorization p).card
      ≤ ((Icc T (2 * T)).filter fun t => 4 * n1 < ((F t + 1) * (F t + 2)).factorization p).card
        + (p ^ (L - (n2 + 1)) + S0.card * (2 * p ^ (n2 + 1))) * (T / p ^ L + 1) := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    refine Nat.add_le_add_left (hC.trans (Nat.mul_le_mul_right _ (hU.trans ?_))) _
    exact Nat.add_le_add hR1 hR2
  have hcast : (T / p ^ L : ℕ) ≤ (T : ℝ) / (p : ℝ) ^ L := by
    have := (Nat.cast_div_le (α := ℝ) (m := T) (n := p ^ L))
    simpa using this
  have hreal : ((((Icc T (2 * T)).filter fun t =>
      ((2 * F t).choose (F t)).factorization p < 2 * ((F t + 1) * (F t + 2)).factorization p).card
      : ℕ) : ℝ)
      ≤ (((Icc T (2 * T)).filter fun t => 4 * n1 < ((F t + 1) * (F t + 2)).factorization p).card
        : ℝ) + Cres * ((T : ℝ) / (p : ℝ) ^ L + 1) := by
    have := (Nat.cast_le (α := ℝ)).2 hnat
    push_cast at this
    refine this.trans ?_
    gcongr
  have hV := card_valuation_large_le hp n1 T
  -- constants
  have hq0 : (0 : ℝ) < (p : ℝ) ^ (n1 + 1) := by positivity
  have hq : 4 / (p : ℝ) ^ (n1 + 1) ≤ ε / 8 := by
    rw [div_le_iff₀ hq0]
    rw [div_lt_iff₀ hε] at hh
    nlinarith
  have hH' : 8 ≤ ε * (p : ℝ) ^ (n2 + 1) := by
    rw [div_lt_iff₀ hε] at hH; linarith
  have hpow : (p : ℝ) ^ L = (p : ℝ) ^ (L - (n2 + 1)) * (p : ℝ) ^ (n2 + 1) := by
    rw [← pow_add]; congr 1; omega
  have hA : (p : ℝ) ^ (L - (n2 + 1)) ≤ ε / 8 * (p : ℝ) ^ L := by
    rw [hpow]
    have : (0 : ℝ) ≤ (p : ℝ) ^ (L - (n2 + 1)) := by positivity
    nlinarith
  have hB : (S0.card : ℝ) * (2 * (p : ℝ) ^ (n2 + 1)) ≤ ε / 8 * (p : ℝ) ^ L := by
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
  have hE : 4 * (((T : ℝ) + 1) / (p : ℝ) ^ (n1 + 1) + 1) ≤ ε / 8 * (T + 1) + 4 := by
    have e : 4 * (((T : ℝ) + 1) / (p : ℝ) ^ (n1 + 1) + 1)
        = 4 / (p : ℝ) ^ (n1 + 1) * (T + 1) + 4 := by ring
    rw [e]
    have : (0 : ℝ) ≤ (T : ℝ) + 1 := by positivity
    exact add_le_add_left (mul_le_mul_of_nonneg_right hq this) 4
  have hTε : 2 * (ε / 8 + 4 + Cres) < ε * T := by
    rw [div_lt_iff₀ hε] at hN
    have := mul_le_mul_of_nonneg_left hTN hε.le
    linarith only [hN, this]
  linarith only [hreal, hV, hD, hE, hTε, hCres0]


end Erdos727

end
