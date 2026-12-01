module

public import problems.rivera_kth_roots.lean.valuation

/-!
# The `p`-adic core

Let `k ≥ 1`, `p` prime, `a = v_p(k)` and `q = p^(a+1)`. Take a sequence `t` with
`F = Σ t_c X^c / c!`, `F(0) = 1` and `θ F = G_k F` (the recurrence of `T_k`, proved in `perm.lean`),
and series `A` as in `IntegralityHyp` (built in `integrality.lean`). Then `t_c ≠ 0` whenever
`c ≡ 0` or `1 (mod q)`. In fact `F_c` has valuation exactly `-g(⌊c/q⌋)`.
-/

@[expose] public section

namespace RiveraKthRoots

open PowerSeries Finset

set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime]

/-- `G_k = Σ_{ℓ ∣ k} (-1)^(ℓ-1) X^ℓ`, so that `θ F = G_k F` for the generating function of `T_k`. -/
noncomputable def Gdiv (k : ℕ) : ℚ⟦X⟧ :=
  mk fun ℓ => if 0 < ℓ ∧ ℓ ∣ k then (-1) ^ (ℓ + 1) else 0

/-- `G∞ = Σ_{ℓ ∈ Λ∞} (-1)^ℓ X^ℓ`, where `ℓ ∈ Λ∞` means that the prime-to-`p` part of `ℓ`
divides `k`, written `ℓ ∣ k p^ℓ`. -/
noncomputable def Ginf (k p : ℕ) : ℚ⟦X⟧ :=
  mk fun ℓ => if 0 < ℓ ∧ ℓ ∣ k * p ^ ℓ then (-1) ^ ℓ else 0

/-- For every `D` there is a series with `p`-integral coefficients and constant term `1` that
satisfies `θ A = G∞ A` up to degree `D` (proved in `integrality.lean`). -/
def IntegralityHyp (k p : ℕ) : Prop :=
  ∀ D : ℕ, ∃ A : ℚ⟦X⟧, coeff 0 A = 1 ∧ (∀ n, VGe p (coeff n A) 0) ∧
    ∀ n ≤ D, coeff n (theta A) = coeff n (Ginf k p * A)

theorem padicValRat_natCast (n : ℕ) : padicValRat p (n : ℚ) = n.factorization p := by
  rw [padicValRat.of_nat, Nat.factorization_def n hp.out]

variable (p) in
/-- `g(N) = N (a+1) + v_p(N!)`, defined by its recursion. -/
noncomputable def gfun (a : ℕ) : ℕ → ℤ
  | 0 => 0
  | N + 1 => gfun a N + (a + 1) + ((N + 1).factorization p : ℤ)

theorem gfun_succ_ge (a N : ℕ) : gfun p a N + 1 ≤ gfun p a (N + 1) := by
  simp only [gfun]; omega

theorem gfun_mono (a : ℕ) {M N : ℕ} (h : M ≤ N) : gfun p a M + (N - M : ℕ) ≤ gfun p a N := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := gfun_succ_ge (p := p) a (M + d)
    have e : M + (d + 1) = M + d + 1 := by omega
    rw [e]
    simp only [Nat.add_sub_cancel_left] at ih ⊢
    omega

theorem gfun_lt (a : ℕ) {M N : ℕ} (h : M < N) : gfun p a M + 1 ≤ gfun p a N := by
  have h1 := gfun_mono (p := p) a h.le
  have h2 : (1 : ℤ) ≤ ((N - M : ℕ) : ℤ) := by exact_mod_cast (by omega : 1 ≤ N - M)
  omega

theorem VGe.neg_one_pow (n : ℕ) : VGe p ((-1 : ℚ) ^ n) 0 := by
  rcases neg_one_pow_eq_or ℚ n with h | h <;> rw [h]
  · exact_mod_cast VGe.of_int (p := p) 1
  · exact_mod_cast VGe.of_int (p := p) (-1)

/-! ### Facts about the coefficients of `G∞ + G_k` -/

theorem dvd_of_not_pow_dvd {k i : ℕ} (hk : k ≠ 0) (hi : i ∣ k * p ^ i)
    (hq : ¬ p ^ (k.factorization p + 1) ∣ i) (hi0 : 0 < i) : i ∣ k := by
  have hp' := hp.out
  have hkp : k * p ^ i ≠ 0 := mul_ne_zero hk (pow_ne_zero _ hp'.ne_zero)
  have h1 := (Nat.factorization_le_iff_dvd hi0.ne' hkp).2 hi
  rw [← Nat.factorization_le_iff_dvd hi0.ne' hk]
  intro r
  by_cases hr : r = p
  · subst hr
    by_contra hlt
    push Not at hlt
    exact hq ((hp'.pow_dvd_iff_le_factorization hi0.ne').2 (by omega))
  · have := h1 r
    rw [Nat.factorization_mul hk (pow_ne_zero _ hp'.ne_zero), Nat.factorization_pow,
      hp'.factorization] at this
    simpa [Finsupp.single_apply, Ne.symm hr] using this

/-- The tail series `G∞ + G_k`. -/
noncomputable def Gtail (k p : ℕ) : ℚ⟦X⟧ := Ginf k p + Gdiv k

theorem coeff_Gtail (k i : ℕ) :
    coeff i (Gtail k p) =
      (if 0 < i ∧ i ∣ k * p ^ i then (-1) ^ i else 0) +
      (if 0 < i ∧ i ∣ k then (-1) ^ (i + 1) else 0) := by
  simp [Gtail, Ginf, Gdiv, coeff_mk]

theorem Gtail_support {k i : ℕ} (hk : k ≠ 0) (h : coeff i (Gtail k p) ≠ 0) :
    0 < i ∧ p ^ (k.factorization p + 1) ∣ i := by
  rw [coeff_Gtail] at h
  by_cases h1 : 0 < i ∧ i ∣ k
  · have h2 : 0 < i ∧ i ∣ k * p ^ i := ⟨h1.1, dvd_mul_of_dvd_left h1.2 _⟩
    simp [h1, h2, pow_succ] at h
  by_cases h2 : 0 < i ∧ i ∣ k * p ^ i
  · refine ⟨h2.1, ?_⟩
    by_contra hq
    exact h1 ⟨h2.1, dvd_of_not_pow_dvd hk h2.2 hq h2.1⟩
  · simp [h1, h2] at h

theorem Gtail_int (k i : ℕ) : VGe p (coeff i (Gtail k p)) 0 := by
  rw [coeff_Gtail]
  refine VGe.add ?_ ?_ <;> split_ifs <;>
    first | exact VGe.zero 0 | exact VGe.neg_one_pow _

theorem Gtail_q (k : ℕ) (hk : k ≠ 0) :
    coeff (p ^ (k.factorization p + 1)) (Gtail k p) ≠ 0 ∧
      padicValRat p (coeff (p ^ (k.factorization p + 1)) (Gtail k p)) = 0 := by
  set q := p ^ (k.factorization p + 1)
  have hq0 : 0 < q := pow_pos hp.out.pos _
  have hnot : ¬ q ∣ k := fun h => by
    have := (hp.out.pow_dvd_iff_le_factorization hk).1 h
    omega
  have hle : k.factorization p + 1 ≤ q := (Nat.lt_pow_self hp.out.one_lt).le
  have hin : q ∣ k * p ^ q := dvd_mul_of_dvd_right (pow_dvd_pow p hle) k
  rw [coeff_Gtail]
  simp only [hq0, hin, hnot, true_and, and_false, ↓reduceIte, add_zero]
  rcases neg_one_pow_eq_or ℚ q with h | h <;> rw [h] <;> simp

/-! ### The coefficients of `e = A F` -/

/-- The tail analysis. If `e(0) = 1` and `n e_n = [X^n] (G e)` for `n ≤ D`, where `G` is
supported on positive multiples of `q`, `p`-integral, and a unit at `q`, then for `n ≤ D`:
`e_n = 0` unless `q ∣ n`, and `e_{qN}` has valuation exactly `-g(N)`. -/
theorem tail_analysis (a : ℕ) (G e : ℚ⟦X⟧) (D : ℕ)
    (hsupp : ∀ i, coeff i G ≠ 0 → 0 < i ∧ p ^ (a + 1) ∣ i)
    (hint : ∀ i, VGe p (coeff i G) 0)
    (hq : coeff (p ^ (a + 1)) G ≠ 0 ∧ padicValRat p (coeff (p ^ (a + 1)) G) = 0)
    (he0 : coeff 0 e = 1)
    (hrec : ∀ n ≤ D, (n : ℚ) * coeff n e = coeff n (G * e)) :
    ∀ n ≤ D, (¬ p ^ (a + 1) ∣ n → coeff n e = 0) ∧
      (p ^ (a + 1) ∣ n → coeff n e ≠ 0 ∧
        padicValRat p (coeff n e) = -gfun p a (n / p ^ (a + 1))) := by
  set q := p ^ (a + 1) with hqdef
  have hq2 : 2 ≤ q := by
    have : 1 < q := Nat.one_lt_pow (by omega) hp.out.one_lt
    omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hnD
  -- every term of `[X^n] (G e)` comes from a smaller index of `e`
  have hterm : ∀ x ∈ antidiagonal n, coeff x.1 G ≠ 0 → x.2 < n ∧ q ∣ x.1 ∧ 0 < x.1 := by
    intro x hx hG
    rw [mem_antidiagonal] at hx
    obtain ⟨h0, hdiv⟩ := hsupp _ hG
    exact ⟨by omega, hdiv, h0⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun h => absurd (dvd_zero q) h, fun _ => ?_⟩
    simp [he0, gfun]
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hen : coeff n e = coeff n (G * e) / n := by
    rw [← hrec n hnD]; field_simp
  refine ⟨fun hndiv => ?_, fun hndiv => ?_⟩
  · rw [hen, coeff_mul, Finset.sum_eq_zero, zero_div]
    intro x hx
    by_cases hG : coeff x.1 G = 0
    · simp [hG]
    obtain ⟨hlt, hqd, -⟩ := hterm x hx hG
    have hx' := mem_antidiagonal.1 hx
    have : ¬ q ∣ x.2 := fun h => hndiv (by rw [← hx']; exact dvd_add hqd h)
    rw [(ih x.2 hlt (by omega)).1 this, mul_zero]
  · obtain ⟨N, rfl⟩ := hndiv
    have hN : 0 < N := by rcases Nat.eq_zero_or_pos N with rfl | h <;> simp_all
    obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_lt hN
    simp only [zero_add] at *
    -- the sum is dominated by the term `(q, q M)`
    have hmem : (q, q * M) ∈ antidiagonal (q * (M + 1)) := by
      rw [mem_antidiagonal]; ring
    have hsum := exact_sum (p := p) (antidiagonal (q * (M + 1)))
      (fun x => coeff x.1 G * coeff x.2 e) (q, q * M) hmem
      (m := -gfun p a M) ?_ ?_ ?_
    rotate_left
    · have := (ih (q * M) (by nlinarith) (by nlinarith)).2 (dvd_mul_right q M)
      exact mul_ne_zero hq.1 this.1
    · have := (ih (q * M) (by nlinarith) (by nlinarith)).2 (dvd_mul_right q M)
      simp only
      rw [padicValRat.mul hq.1 this.1, hq.2, this.2, Nat.mul_div_cancel_left _ (by omega)]
      ring
    · intro x hx hne
      by_cases hG : coeff x.1 G = 0
      · simp [hG, VGe]
      obtain ⟨hlt, hqd, hpos⟩ := hterm x hx hG
      have hx' := mem_antidiagonal.1 hx
      obtain ⟨m, hm⟩ := hqd
      have hm2 : 2 ≤ m := by
        rcases m with _ | _ | m
        · simp at hm; omega
        · exfalso; apply hne; ext <;> simp_all; omega
        · omega
      have hmle : m ≤ M + 1 := by
        have : q * m ≤ q * (M + 1) := by omega
        exact Nat.le_of_mul_le_mul_left this (by omega)
      have hx2 : x.2 = q * (M + 1 - m) := by
        have := Nat.mul_sub q (M + 1) m
        omega
      have ihx := ih x.2 hlt (by omega)
      have hvx : VGe p (coeff x.2 e) (-gfun p a M + 1) := by
        by_cases hz : coeff x.2 e = 0
        · exact Or.inl hz
        have := (ihx.2 ⟨_, hx2⟩).2
        right
        rw [this, hx2, Nat.mul_div_cancel_left _ (by omega)]
        have := gfun_lt (p := p) a (show M + 1 - m < M by omega)
        omega
      simpa using (hint x.1).mul hvx
    rw [hen, coeff_mul]
    have hdiv := exact_div (p := p) hsum.1 hsum.2 hnq rfl
    refine ⟨hdiv.1, ?_⟩
    rw [hdiv.2, Nat.mul_div_cancel_left _ (by omega)]
    have hval : padicValRat p ((q * (M + 1) : ℕ) : ℚ) = (a + 1) + ((M + 1).factorization p : ℤ) := by
      rw [padicValRat_natCast, Nat.factorization_mul (by omega) (by omega), hqdef,
        Nat.factorization_pow, hp.out.factorization]
      simp
    rw [hval]
    simp only [gfun]
    push_cast
    ring

/-- `p`-integrality of the inverse of a `p`-integral series with constant term `1`. -/
theorem inv_integral (A : ℚ⟦X⟧) (h0 : coeff 0 A = 1) (hA : ∀ n, VGe p (coeff n A) 0) :
    ∀ n, VGe p (coeff n A⁻¹) 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rw [coeff_inv]
  have hc : constantCoeff A = 1 := by rw [← coeff_zero_eq_constantCoeff_apply]; exact h0
  split_ifs with hn
  · rw [hc]; simpa using VGe.of_int (p := p) 1
  · rw [hc, inv_one, neg_one_mul]
    refine (VGe.sum _ _ 0 fun x hx => ?_).neg
    split_ifs with hlt
    · simpa using (hA x.1).mul (ih x.2 hlt)
    · exact VGe.zero 0

/-- **The core theorem.** Under the two hypotheses, `t_c ≠ 0` whenever `c ≡ 0, 1 (mod q)`,
and `[X^c] F` has valuation exactly `-g(⌊c/q⌋)`. -/
theorem core (k : ℕ) (hk : k ≠ 0) (t : ℕ → ℤ)
    (hF0 : t 0 = 1)
    (hF : theta (mk fun c => (t c : ℚ) / c.factorial) =
      Gdiv k * mk fun c => (t c : ℚ) / c.factorial)
    (hA : IntegralityHyp k p) (c : ℕ)
    (hc : c % p ^ (k.factorization p + 1) = 0 ∨ c % p ^ (k.factorization p + 1) = 1) :
    t c ≠ 0 ∧ padicValRat p ((t c : ℚ) / c.factorial) =
      -gfun p (k.factorization p) (c / p ^ (k.factorization p + 1)) := by
  set a := k.factorization p
  set q := p ^ (a + 1) with hqdef
  set F : ℚ⟦X⟧ := mk fun c => (t c : ℚ) / c.factorial with hFdef
  have hq2 : 2 ≤ q := by
    have : 1 < q := Nat.one_lt_pow (by omega) hp.out.one_lt
    omega
  obtain ⟨A, hA0, hAint, hArec⟩ := hA (c + 1)
  set e := A * F with hedef
  have hF00 : coeff 0 F = 1 := by simp [hFdef, coeff_mk, hF0]
  have he0 : coeff 0 e = 1 := by
    simp [hedef, coeff_mul, hA0, hF00]
  -- the recurrence for `e`
  have herec : ∀ n ≤ c + 1, (n : ℚ) * coeff n e = coeff n (Gtail k p * e) := by
    intro n hn
    rw [← coeff_theta, hedef, theta_mul, map_add, hF]
    have h1 := coeff_mul_congr (R := F) hArec n hn
    rw [h1]
    simp only [Gtail]
    rw [← map_add]
    congr 1
    ring
  have htail := tail_analysis (p := p) a (Gtail k p) e (c + 1)
    (fun i hi => Gtail_support hk hi) (fun i => Gtail_int k i) (Gtail_q k hk) he0 herec
  -- `A` has `A_1 = -1`, so `A⁻¹ = 1 + X + ...`
  have hA1 : coeff 1 A = -1 := by
    have := hArec 1 (by omega)
    rw [coeff_theta, coeff_mul, Nat.antidiagonal_succ] at this
    simp [Ginf, coeff_mk, hA0] at this
    linarith
  have hc0 : constantCoeff A ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hA0]; exact one_ne_zero
  set V := A⁻¹ with hVdef
  have hAV : A * V = 1 := PowerSeries.mul_inv_cancel A hc0
  have hV0 : coeff 0 V = 1 := by
    have := congrArg (coeff 0) hAV
    simpa [coeff_mul, hA0] using this
  have hV1 : coeff 1 V = 1 := by
    have := congrArg (coeff 1) hAV
    simp [coeff_mul, Nat.antidiagonal_succ, hA0, hA1, hV0] at this
    linarith
  have hVint := inv_integral A hA0 hAint
  have hFV : F = V * e := by
    rw [hedef, ← mul_assoc, hVdef, PowerSeries.inv_mul_cancel _ hc0, one_mul]
  -- `c = q N + ε`
  set N := c / q
  set ε := c % q
  have hcN : c = q * N + ε := (Nat.div_add_mod c q).symm
  have hε : ε ≤ 1 := by rcases hc with h | h <;> omega
  have hmem : (ε, q * N) ∈ antidiagonal c := by rw [mem_antidiagonal]; omega
  have hmain := (htail (q * N) (by omega)).2 (dvd_mul_right q N)
  rw [Nat.mul_div_cancel_left _ (by omega)] at hmain
  have hsum := exact_sum (p := p) (antidiagonal c) (fun x => coeff x.1 V * coeff x.2 e)
    (ε, q * N) hmem (m := -gfun p a N) ?_ ?_ ?_
  rotate_left
  · have hVε : coeff ε V = 1 := by
      rcases hc with h | h
      · simp only [ε, h, hV0]
      · simp only [ε, h, hV1]
    simp only [hVε, one_mul]; exact hmain.1
  · have hVε : coeff ε V = 1 := by
      rcases hc with h | h
      · simp only [ε, h, hV0]
      · simp only [ε, h, hV1]
    simp only [hVε, one_mul]; exact hmain.2
  · intro x hx hne
    have hx' := mem_antidiagonal.1 hx
    by_cases hdiv : q ∣ x.2
    · obtain ⟨N', hN'⟩ := hdiv
      have hN'lt : N' < N := by
        by_contra hge
        push Not at hge
        rcases hge.eq_or_lt with h | h
        · apply hne; ext
          · simp only; subst h; nlinarith
          · simp only; rw [hN', h]
        · have : q * (N + 1) ≤ q * N' := Nat.mul_le_mul_left q h
          nlinarith
      have h2 := (htail x.2 (by omega)).2 ⟨N', hN'⟩
      have hd : x.2 / q = N' := by rw [hN', Nat.mul_div_cancel_left _ (by omega)]
      rw [hd] at h2
      have hge : VGe p (coeff x.2 e) (-gfun p a N + 1) := by
        right; rw [h2.2]
        have := gfun_lt (p := p) a hN'lt
        omega
      simpa using (hVint x.1).mul hge
    · rw [(htail x.2 (by omega)).1 hdiv, mul_zero]; exact VGe.zero _
  have hcoef : coeff c F = (t c : ℚ) / c.factorial := by simp [hFdef, coeff_mk]
  rw [hFV, coeff_mul] at hcoef
  rw [← hcoef]
  refine ⟨fun h0 => hsum.1 ?_, hsum.2⟩
  rw [hcoef, h0]; simp

end RiveraKthRoots

end
