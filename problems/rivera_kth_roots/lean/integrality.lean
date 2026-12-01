module

public import problems.rivera_kth_roots.lean.core
public import Mathlib.NumberTheory.Padics.MahlerBasis
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# `p`-integrality of `E(-x)`

Let `k' = k / p^(v_p k)` be the prime-to-`p` part of `k` and `Λ∞ = {ℓ ≥ 1 : ℓ ∣ k p^ℓ}`. We build,
for every `D`, a series `A` with `A(0) = 1`, `p`-integral coefficients, and `θ A = G∞ A` up to
degree `D`. It is the finite product

  `A = ∏_{d ∣ k', 1 ≤ n ≤ D, p ∤ n} (1 - (-X)^(d n))^(-μ(n)/(d n))`.

Each factor has `p`-integral coefficients, because `μ(n)/(d n) ∈ ℤ_(p)` and binomial coefficients
of `p`-adic integers are `p`-adic integers (`ℤ_[p]` is a binomial ring). The logarithmic
derivatives add up to `G∞` in degrees `≤ D` by the Möbius identity
`Σ_{d ∣ k'} Σ_{p ∤ n, d n ∣ N} μ(n) = [N ∈ Λ∞]`.
-/

@[expose] public section

namespace RiveraKthRoots

open PowerSeries Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

set_option linter.unusedSectionVars false

variable {p : ℕ} [hp : Fact p.Prime]

/-! ### `p`-integrality through `ℤ_[p]` -/

theorem VGe_iff_norm (x : ℚ) : VGe p x 0 ↔ ‖(x : ℚ_[p])‖ ≤ 1 := by
  rw [Padic.eq_padicNorm]
  by_cases hx : x = 0
  · simp [hx, VGe]
  rw [padicNorm.eq_zpow_of_ne_zero hx]
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  simp only [VGe, hx, false_or]
  push_cast
  rw [zpow_le_one_iff_right₀ h1]
  omega

/-- `bin α j = α (α+1) ⋯ (α+j-1) / j!`, the coefficient of `z^j` in `(1-z)^(-α)`. -/
noncomputable def bin (α : ℚ) : ℕ → ℚ
  | 0 => 1
  | j + 1 => (α + j) / (j + 1) * bin α j

theorem bin_mul_factorial (α : ℚ) (j : ℕ) : bin α j * j.factorial = ∏ i ∈ range j, (α + i) := by
  induction j with
  | zero => simp [bin]
  | succ j ih =>
    rw [bin, prod_range_succ, ← ih, Nat.factorial_succ]
    push_cast
    field_simp

theorem ascPochhammer_eval_eq_prod {R : Type*} [CommSemiring R] (r : R) (j : ℕ) :
    (ascPochhammer R j).eval r = ∏ i ∈ range j, (r + i) := by
  induction j with
  | zero => simp
  | succ j ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

theorem bin_int {α : ℚ} (hα : VGe p α 0) (j : ℕ) : VGe p (bin α j) 0 := by
  rw [VGe_iff_norm] at hα ⊢
  set r : ℤ_[p] := ⟨(α : ℚ_[p]), hα⟩
  have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer r j
  rw [Polynomial.ascPochhammer_smeval_eq_eval, ascPochhammer_eval_eq_prod, nsmul_eq_mul] at h1
  have h2 := congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) h1
  simp only [PadicInt.coe_mul, PadicInt.coe_natCast] at h2
  rw [show ((∏ i ∈ range j, (r + i) : ℤ_[p]) : ℚ_[p]) = ∏ i ∈ range j, ((α : ℚ_[p]) + i) from
    map_prod PadicInt.Coe.ringHom _ _ |>.trans
      (prod_congr rfl fun i _ => by
        rw [PadicInt.Coe.ringHom_apply, PadicInt.coe_add, PadicInt.coe_natCast])] at h2
  have h3 := congrArg (fun x : ℚ => (x : ℚ_[p])) (bin_mul_factorial α j)
  push_cast at h3
  rw [← h3, mul_comm] at h2
  have hf : ((j.factorial : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have h4 : ((Ring.multichoose r j : ℤ_[p]) : ℚ_[p]) = (bin α j : ℚ_[p]) :=
    mul_right_cancel₀ hf h2
  rw [← h4, ← PadicInt.norm_def]
  exact PadicInt.norm_le_one _

theorem VGe_int_div {z : ℤ} {m : ℕ} (hm : m ≠ 0) (hpm : ¬ p ∣ m) :
    VGe p ((z : ℚ) / (m : ℚ)) 0 := by
  by_cases hz : z = 0
  · simp [hz, VGe]
  right
  rw [padicValRat.div (by exact_mod_cast hz) (by exact_mod_cast hm), padicValRat.of_int,
    padicValRat_natCast, Nat.factorization_eq_zero_of_not_dvd hpm]
  simp

/-! ### One factor `(1 - (-X)^m)^(-α)` -/

/-- `(1 - (-X)^m)^(-α)`. -/
noncomputable def Pser (m : ℕ) (α : ℚ) : ℚ⟦X⟧ :=
  mk fun n => if m ∣ n then (-1) ^ n * bin α (n / m) else 0

/-- Its logarithmic derivative `θ P / P`. -/
noncomputable def Hser (m : ℕ) (α : ℚ) : ℚ⟦X⟧ :=
  mk fun n => if 0 < n ∧ m ∣ n then α * m * (-1) ^ n else 0

theorem coeff_mul_one_sub (f : ℚ⟦X⟧) (s : ℚ) (m n : ℕ) :
    coeff n (f * (1 - C s * X ^ m)) = coeff n f - if m ≤ n then s * coeff (n - m) f else 0 := by
  rw [mul_sub, mul_one, map_sub, show f * (C s * X ^ m) = C s * (f * X ^ m) by ring, coeff_C_mul,
    coeff_mul_X_pow']
  split_ifs <;> simp

theorem theta_Pser {m : ℕ} (hm : 0 < m) (α : ℚ) : theta (Pser m α) = Hser m α * Pser m α := by
  set u : ℚ⟦X⟧ := 1 - C ((-1) ^ m) * X ^ m with hudef
  have hu : u ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    rw [hudef, map_sub, coeff_C_mul, coeff_X_pow] at this
    simp [hm.ne] at this
  have ha : theta (Pser m α) * u = C (α * m * (-1) ^ m) * (X ^ m * Pser m α) := by
    ext n
    rw [hudef, coeff_mul_one_sub, coeff_C_mul, coeff_X_pow_mul', coeff_theta]
    rcases Nat.lt_or_ge n m with hnm | hnm
    · simp only [not_le.2 hnm, ↓reduceIte, sub_zero, mul_zero]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      have : ¬ m ∣ n := fun h => absurd (Nat.le_of_dvd hn h) (by omega)
      simp [Pser, coeff_mk, this]
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hnm
      simp only [hnm, ↓reduceIte, Nat.add_sub_cancel_left, coeff_theta]
      by_cases hd : m ∣ n'
      · obtain ⟨j, rfl⟩ := hd
        have e1 : m ∣ m + m * j := ⟨j + 1, by ring⟩
        have e2 : (m + m * j) / m = j + 1 := by
          rw [show m + m * j = m * (j + 1) by ring, Nat.mul_div_cancel_left _ hm]
        simp only [Pser, coeff_mk, e1, e2, dvd_mul_right, ↓reduceIte,
          Nat.mul_div_cancel_left _ hm, bin]
        have hj : (j : ℚ) + 1 ≠ 0 := by positivity
        push_cast
        field_simp
        ring
      · have : ¬ m ∣ m + n' := fun h => hd ((Nat.dvd_add_right (dvd_refl m)).1 h)
        simp [Pser, coeff_mk, hd, this]
  have hb : Hser m α * u = C (α * m * (-1) ^ m) * X ^ m := by
    ext n
    rw [hudef, coeff_mul_one_sub, coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge n m with hnm | hnm
    · have : ¬ (0 < n ∧ m ∣ n) := fun h => absurd (Nat.le_of_dvd h.1 h.2) (by omega)
      simp [Hser, coeff_mk, this, not_le.2 hnm, hnm.ne]
    · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hnm
      simp only [hnm, ↓reduceIte, Nat.add_sub_cancel_left, Hser, coeff_mk]
      have hdd : m ∣ m + n' ↔ m ∣ n' := Nat.dvd_add_right (dvd_refl m)
      rcases Nat.eq_zero_or_pos n' with rfl | hn'
      · simp [hm.ne']
      · have hne : m + n' ≠ m := by omega
        simp only [hne, ↓reduceIte, hdd, hn', true_and, show 0 < m + n' by omega]
        split_ifs <;> ring
  apply mul_right_cancel₀ hu
  rw [ha, show Hser m α * Pser m α * u = (Hser m α * u) * Pser m α by ring, hb]
  ring

theorem Pser_int {m : ℕ} {α : ℚ} (hα : VGe p α 0) (n : ℕ) : VGe p (coeff n (Pser m α)) 0 := by
  rw [Pser, coeff_mk]
  split_ifs
  · simpa using (VGe.neg_one_pow (p := p) n).mul (bin_int hα (n / m))
  · exact VGe.zero 0

theorem coeff_zero_Pser (m : ℕ) (α : ℚ) : coeff 0 (Pser m α) = 1 := by
  simp [Pser, coeff_mk, bin]

/-! ### Products -/

theorem theta_one : theta (1 : ℚ⟦X⟧) = 0 := by
  ext n; rw [coeff_theta]; rcases n with _ | n <;> simp

theorem theta_prod {ι : Type*} (s : Finset ι) (f g : ι → ℚ⟦X⟧)
    (h : ∀ i ∈ s, theta (f i) = g i * f i) :
    theta (∏ i ∈ s, f i) = (∑ i ∈ s, g i) * ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [theta_one]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, theta_mul, h a (mem_insert_self a s),
      ih fun i hi => h i (mem_insert_of_mem hi)]
    ring

theorem VGe_coeff_mul {f g : ℚ⟦X⟧} (hf : ∀ n, VGe p (coeff n f) 0)
    (hg : ∀ n, VGe p (coeff n g) 0) (n : ℕ) : VGe p (coeff n (f * g)) 0 := by
  rw [coeff_mul]
  exact VGe.sum _ _ _ fun x _ => by simpa using (hf x.1).mul (hg x.2)

theorem VGe_coeff_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ⟦X⟧)
    (h : ∀ i ∈ s, ∀ n, VGe p (coeff n (f i)) 0) (n : ℕ) :
    VGe p (coeff n (∏ i ∈ s, f i)) 0 := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    rw [prod_empty, coeff_one]
    split_ifs
    · exact_mod_cast VGe.of_int (p := p) 1
    · exact VGe.zero 0
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact VGe_coeff_mul (h a (mem_insert_self _ _)) (ih fun i hi => h i (mem_insert_of_mem hi)) n

/-! ### The Möbius identity -/

/-- The index set `{(d, n) : d ∣ k', 1 ≤ n ≤ D, p ∤ n}`. -/
def Idx (k p D : ℕ) : Finset (ℕ × ℕ) :=
  ((k / p ^ k.factorization p).divisors ×ˢ Icc 1 D).filter fun x => ¬ p ∣ x.2

theorem sum_moebius_divisors {M : ℕ} :
    ∑ n ∈ M.divisors, (μ n : ℤ) = if M = 1 then 1 else 0 := by
  have := congrArg (fun f : ArithmeticFunction ℤ => f M) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply] at this
  exact this

theorem divisors_filter_eq {M : ℕ} (hM : M ≠ 0) :
    M.divisors.filter (fun n => ¬ p ∣ n) = (M / p ^ M.factorization p).divisors := by
  have hM' := Nat.ordCompl_pos p hM
  ext n
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hn, -⟩, hpn⟩
    refine ⟨?_, hM'.ne'⟩
    have hcop : Nat.Coprime n (p ^ M.factorization p) :=
      Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hpn).symm
    have : n ∣ p ^ M.factorization p * (M / p ^ M.factorization p) := by
      rwa [Nat.ordProj_mul_ordCompl_eq_self]
    exact hcop.dvd_of_dvd_mul_left this
  · rintro ⟨hn, -⟩
    exact ⟨⟨hn.trans (Nat.ordCompl_dvd M p), hM⟩,
      fun h => Nat.not_dvd_ordCompl hp.out hM (h.trans hn)⟩

theorem ordCompl_dvd_iff {k N : ℕ} (hN : 0 < N) :
    N / p ^ N.factorization p ∣ k / p ^ k.factorization p ↔ N ∣ k * p ^ N := by
  constructor
  · intro h
    have h1 : p ^ N.factorization p ∣ p ^ N := by
      refine pow_dvd_pow p ?_
      have := Nat.ordProj_le p hN.ne'
      have := Nat.lt_pow_self (n := N.factorization p) hp.out.one_lt
      omega
    have h2 : N / p ^ N.factorization p ∣ k := h.trans (Nat.ordCompl_dvd k p)
    conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self N p]
    rw [mul_comm k]
    exact mul_dvd_mul h1 h2
  · intro h
    have := Nat.ordCompl_dvd_ordCompl_of_dvd h p
    rwa [Nat.ordCompl_mul, Nat.ordCompl_self_pow hp.out, mul_one] at this

theorem moebius_identity {k D N : ℕ} (hk : k ≠ 0) (hN : 0 < N) (hND : N ≤ D) :
    ∑ x ∈ Idx k p D, (if x.1 * x.2 ∣ N then (μ x.2 : ℤ) else 0) =
      if N ∣ k * p ^ N then 1 else 0 := by
  classical
  set k' := k / p ^ k.factorization p with hk'def
  have hk' : k' ≠ 0 := (Nat.ordCompl_pos p hk).ne'
  have hpk' : ¬ p ∣ k' := Nat.not_dvd_ordCompl hp.out hk
  set N' := N / p ^ N.factorization p with hN'def
  have inner : ∀ d ∈ k'.divisors,
      ∑ n ∈ Icc 1 D, (if ¬ p ∣ n then (if d * n ∣ N then (μ n : ℤ) else 0) else 0) =
        if N' = d then 1 else 0 := by
    intro d hd
    have hdk : d ∣ k' := Nat.dvd_of_mem_divisors hd
    have hd0 : d ≠ 0 := fun h => hk' (Nat.eq_zero_of_zero_dvd (h ▸ hdk))
    have hpd : ¬ p ∣ d := fun h => hpk' (h.trans hdk)
    simp_rw [← ite_and]
    by_cases hdN : d ∣ N
    · obtain ⟨M, rfl⟩ := hdN
      have hM : M ≠ 0 := by rintro rfl; simp at hN
      have hfil : (Icc 1 D).filter (fun n => ¬ p ∣ n ∧ d * n ∣ d * M) =
          (M / p ^ M.factorization p).divisors := by
        rw [← divisors_filter_eq hM]
        ext n
        simp only [mem_filter, mem_Icc, Nat.mem_divisors, Nat.mul_dvd_mul_iff_left
          (Nat.pos_of_ne_zero hd0)]
        constructor
        · rintro ⟨-, hpn, hnM⟩; exact ⟨⟨hnM, hM⟩, hpn⟩
        · rintro ⟨⟨hnM, -⟩, hpn⟩
          have h1 := Nat.pos_of_dvd_of_pos hnM (Nat.pos_of_ne_zero hM)
          have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hnM
          have h3 : M ≤ d * M := Nat.le_mul_of_pos_left M (Nat.pos_of_ne_zero hd0)
          exact ⟨⟨h1, by omega⟩, hpn, hnM⟩
      rw [← sum_filter, hfil, sum_moebius_divisors]
      have hN' : N' = d * (M / p ^ M.factorization p) := by
        rw [hN'def, Nat.ordCompl_mul,
          (Nat.ordCompl_eq_self_iff_zero_or_not_dvd d hp.out).2 (Or.inr hpd)]
      rw [hN']
      congr 1
      apply propext
      constructor
      · rintro h; rw [h, mul_one]
      · intro h
        exact (Nat.mul_eq_left hd0).1 h
    · have hne : N' ≠ d := by rintro rfl; exact hdN (Nat.ordCompl_dvd N p)
      simp only [hne, ↓reduceIte]
      refine sum_eq_zero fun n _ => ?_
      have : ¬ (¬ p ∣ n ∧ d * n ∣ N) := fun h => hdN (Dvd.dvd.trans (Dvd.intro n rfl) h.2)
      simp only [this, ↓reduceIte]
  rw [Idx, sum_filter, sum_product, sum_congr rfl inner, sum_ite_eq]
  by_cases h : N ∣ k * p ^ N
  · have h2 : N' ∈ k'.divisors := Nat.mem_divisors.2 ⟨(ordCompl_dvd_iff hN).2 h, hk'⟩
    simp only [h, h2, ↓reduceIte]
  · have h2 : N' ∉ k'.divisors := fun h' =>
      h ((ordCompl_dvd_iff hN).1 (Nat.dvd_of_mem_divisors h'))
    simp only [h, h2, ↓reduceIte]

/-! ### The product -/

/-- The truncated product `∏ (1 - (-X)^(d n))^(-μ(n)/(d n))`. -/
noncomputable def Aser (k p D : ℕ) : ℚ⟦X⟧ :=
  ∏ x ∈ Idx k p D, Pser (x.1 * x.2) ((μ x.2 : ℚ) / ((x.1 * x.2 : ℕ) : ℚ))

theorem mem_Idx {k D : ℕ} (hk : k ≠ 0) {x : ℕ × ℕ} (hx : x ∈ Idx k p D) :
    x.1 * x.2 ≠ 0 ∧ ¬ p ∣ x.1 * x.2 := by
  simp only [Idx, mem_filter, mem_product, Nat.mem_divisors, mem_Icc] at hx
  obtain ⟨⟨⟨hd, hk'⟩, hn1, -⟩, hpn⟩ := hx
  have hd0 : x.1 ≠ 0 := fun h => hk' (Nat.eq_zero_of_zero_dvd (h ▸ hd))
  refine ⟨mul_ne_zero hd0 (by omega), fun h => ?_⟩
  rcases (Nat.Prime.dvd_mul hp.out).1 h with h | h
  · exact Nat.not_dvd_ordCompl hp.out hk (h.trans hd)
  · exact hpn h

theorem integrality {k : ℕ} (hk : k ≠ 0) : IntegralityHyp k p := by
  intro D
  refine ⟨Aser k p D, ?_, ?_, ?_⟩
  · rw [Aser, coeff_zero_eq_constantCoeff_apply, map_prod]
    exact prod_eq_one fun x _ => by rw [← coeff_zero_eq_constantCoeff_apply, coeff_zero_Pser]
  · exact VGe_coeff_prod _ _ fun x hx =>
      Pser_int (VGe_int_div (mem_Idx hk hx).1 (mem_Idx hk hx).2)
  · intro n hn
    rw [Aser, theta_prod _ _ _ fun x hx => theta_Pser (Nat.pos_of_ne_zero (mem_Idx hk hx).1) _]
    refine coeff_mul_congr (fun i hi => ?_) n hn
    rw [map_sum, Ginf, coeff_mk]
    simp only [Hser, coeff_mk]
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    have key := moebius_identity (p := p) hk hi0 hi
    have hcast := congrArg (fun z : ℤ => (z : ℚ) * (-1) ^ i) key
    simp only [Int.cast_sum, sum_mul] at hcast
    simp only [hi0, true_and]
    convert hcast using 1
    · refine sum_congr rfl fun x hx => ?_
      have hm := (mem_Idx hk hx).1
      have h1 : (x.1 : ℚ) ≠ 0 := by exact_mod_cast (mul_ne_zero_iff.1 hm).1
      have h2 : (x.2 : ℚ) ≠ 0 := by exact_mod_cast (mul_ne_zero_iff.1 hm).2
      split_ifs
      · push_cast
        field_simp
      · simp
    · split_ifs <;> simp

end RiveraKthRoots

end
