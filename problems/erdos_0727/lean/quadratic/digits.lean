module

public import problems.erdos_0727.lean.quadratic.basic
public import problems.erdos_0727.lean.analytic.weyl_sum
public import problems.erdos_0727.lean.analytic.box_count
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 3 of the note: the base-`p` digits of `quad A B C t` equidistribute

Fix a prime `p` and a class `t ≡ t₀ (mod p)`, and run over `t = t₀ + p·s`. Then
`n = A p² s² + (2 A t₀ + B) p·s + quad A B C t₀` and the fractions `n/p^j`, `j = 2, …, d+1`,
are quadratic polynomials in `s`. All we use is `p ∤ 2 A t₀ + B`.

* `two_mul_mod_lt_iff`: there is no carry at position `j` if and only if
  `{n/p^j} < 1/2`.
* `norm_sum_e_digitPhase_le_quad`: exponential sums with fixed frequencies `h ≠ 0`
  are `o(L)`, uniformly over the prime range (17) of the note. Uses
  `norm_sum_e_quadratic_le` if some `h_j` with `j ≥ 3` is nonzero, and the geometric
  sum (`linBound`) if only `h_2` is.
* `card_no_carry_le_quad`: equation (22): the proportion of `s` with no carry at
  positions `2, …, d+1` is at most `2^(−d) + ε`.

The range in the note is `X^δ ≤ p ≤ X^(1/2−η)`, `p ≤ X^(2/J−η)` with `J = d + 1`, and
the length is `L ≍ X/p`. Here we ask for `p^(d+1) ≤ X^(2−η)` (equivalent up to changing
`η`) and `X/(7p) ≤ L`.
-/

@[expose] public section

namespace Erdos727

open Finset Real

/-- Phase `Σ_j h_j·quad A B C (t₀ + p·s)/p^(j+2)`, with `j : Fin d`. -/
noncomputable def digitPhaseQ (A B C d p t₀ : ℕ) (h : Fin d → ℤ) (s : ℕ) : ℝ :=
  ∑ j : Fin d, (h j : ℝ) * ((quad A B C (t₀ + p * s) : ℝ) / (p : ℝ) ^ ((j : ℕ) + 2))

theorem eInt (m : ℤ) : e (m : ℝ) = 1 := by
  unfold e
  have := Complex.exp_int_mul_two_pi_mul_I m
  rw [← this]
  congr 1
  push_cast
  ring

theorem eAddInt (x : ℝ) (m : ℤ) : e (x + m) = e x := by
  rw [e_add, eInt, mul_one]

/-- Coefficients `h_j` extended by zero to all of `ℕ`. -/
def digitCoeff (d : ℕ) (h : Fin d → ℤ) (j : ℕ) : ℤ := if hj : j < d then h ⟨j, hj⟩ else 0

/-- Coefficient of `s²` without the term `j = 0`. -/
noncomputable def digitAQ (A d p : ℕ) (g : ℕ → ℤ) : ℝ :=
  ∑ j ∈ Ico 1 d, (g j : ℝ) * ((A : ℝ) / (p : ℝ) ^ j)

/-- Coefficient of `s`. -/
noncomputable def digitBQ (A B d p t₀ : ℕ) (g : ℕ → ℤ) : ℝ :=
  (2 * (A : ℝ) * (t₀ : ℝ) + B) * ∑ j ∈ range d, (g j : ℝ) * (1 / (p : ℝ) ^ (j + 1))

/-- Constant term. -/
noncomputable def digitCQ (A B C d p t₀ : ℕ) (g : ℕ → ℤ) : ℝ :=
  (quad A B C t₀ : ℝ) * ∑ j ∈ range d, (g j : ℝ) / (p : ℝ) ^ (j + 2)

theorem digitPhaseEqRangeQ (A B C d p t₀ : ℕ) (h : Fin d → ℤ) (s : ℕ) :
    digitPhaseQ A B C d p t₀ h s =
      ∑ j ∈ range d, (digitCoeff d h j : ℝ) * ((quad A B C (t₀ + p * s) : ℝ) / (p : ℝ) ^ (j + 2)) := by
  unfold digitPhaseQ
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [digitCoeff, j.2]

theorem phaseDecompQ (A B C d p t₀ : ℕ) (g : ℕ → ℤ) (hp : (p : ℝ) ≠ 0) (s : ℕ) :
    ∑ j ∈ range d, (g j : ℝ) * ((quad A B C (t₀ + p * s) : ℝ) / (p : ℝ) ^ (j + 2)) =
      (∑ j ∈ range d, (g j : ℝ) * ((A : ℝ) / (p : ℝ) ^ j)) * (s : ℝ) ^ 2 +
        digitBQ A B d p t₀ g * s + digitCQ A B C d p t₀ g := by
  unfold digitBQ digitCQ
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold quad
  push_cast
  field_simp
  ring

theorem normSumDigitPhaseEqQ (A B C d p t₀ : ℕ) (h : Fin d → ℤ) (hd : 0 < d) (hp : (p : ℝ) ≠ 0)
    (S L : ℕ) :
    ‖∑ s ∈ Ico S (S + L), e (digitPhaseQ A B C d p t₀ h s)‖ =
      ‖∑ s ∈ Ico S (S + L),
        e (digitAQ A d p (digitCoeff d h) * (s : ℝ) ^ 2 + digitBQ A B d p t₀ (digitCoeff d h) * s)‖ := by
  have hA : ∑ j ∈ range d, (digitCoeff d h j : ℝ) * ((A : ℝ) / (p : ℝ) ^ j) =
      (((A : ℤ) * digitCoeff d h 0 : ℤ) : ℝ) + digitAQ A d p (digitCoeff d h) := by
    unfold digitAQ
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hd]
    push_cast
    simp
    ring
  have key : ∀ s : ℕ, e (digitPhaseQ A B C d p t₀ h s) =
      e (digitCQ A B C d p t₀ (digitCoeff d h)) *
        e (digitAQ A d p (digitCoeff d h) * (s : ℝ) ^ 2 + digitBQ A B d p t₀ (digitCoeff d h) * s) := by
    intro s
    rw [digitPhaseEqRangeQ, phaseDecompQ A B C d p t₀ _ hp, hA]
    have : ((((A : ℤ) * digitCoeff d h 0 : ℤ) : ℝ) + digitAQ A d p (digitCoeff d h)) * (s : ℝ) ^ 2 +
        digitBQ A B d p t₀ (digitCoeff d h) * s + digitCQ A B C d p t₀ (digitCoeff d h) =
        (digitAQ A d p (digitCoeff d h) * (s : ℝ) ^ 2 + digitBQ A B d p t₀ (digitCoeff d h) * s +
          digitCQ A B C d p t₀ (digitCoeff d h)) + (((A : ℤ) * digitCoeff d h 0 * (s : ℤ) ^ 2 : ℤ) : ℝ) := by
      push_cast
      ring
    rw [this, eAddInt, e_add, mul_comm]
  rw [Finset.sum_congr rfl (fun s _ => key s), ← Finset.mul_sum, norm_mul, norm_e, one_mul]

theorem linBound (p : ℕ) (hp : p.Prime) (a : ℤ) (hpa : ¬ (p : ℤ) ∣ a) (N M : ℕ) :
    ‖∑ s ∈ Ico N (N + M), e (((a : ℝ) / p) * s)‖ ≤ p / 2 := by
  have hPpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  set θ : ℝ := (a : ℝ) / p with hθ
  set m : ℤ := round θ with hm
  set θ' : ℝ := θ - m with hθ'
  have hterm : ∀ s : ℕ, e (θ * s) = e (θ' * s) := by
    intro s
    have : θ * s = θ' * s + ((m * s : ℤ) : ℝ) := by
      rw [hθ']
      push_cast
      ring
    rw [this, eAddInt]
  have hθ'abs : |θ'| ≤ 1 / 2 := abs_sub_round θ
  have hθ'eq : θ' = ((a - m * p : ℤ) : ℝ) / p := by
    rw [hθ', hθ]
    push_cast
    field_simp
  have hnz : a - m * p ≠ 0 := by
    intro h0
    apply hpa
    exact ⟨m, by linarith⟩
  have hge : (1 : ℝ) ≤ |((a - m * p : ℤ) : ℝ)| := by
    have := Int.one_le_abs hnz
    exact_mod_cast this
  have hθ'ge : 1 / (p : ℝ) ≤ |θ'| := by
    rw [hθ'eq, abs_div, abs_of_pos hPpos]
    exact div_le_div_of_nonneg_right hge hPpos.le
  have hne : θ' ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hθ'ge
    have : 0 < 1 / (p : ℝ) := by positivity
    linarith
  rw [Finset.sum_congr rfl (fun s _ => hterm s)]
  refine (norm_sum_e_linear_le θ' N M hne hθ'abs).trans ?_
  have h1 : 1 ≤ |θ'| * p := by
    have := mul_le_mul_of_nonneg_right hθ'ge hPpos.le
    rwa [one_div, inv_mul_cancel₀ hPpos.ne'] at this
  have hpos : 0 < |θ'| := abs_pos.mpr hne
  rw [div_le_iff₀ (by positivity)]
  nlinarith

theorem eventuallyOneAddLogLe (d : ℕ) {c₁ c₂ a : ℝ} (h1 : 0 < c₁) (h2 : 0 < c₂) (ha : 0 < a) :
    ∀ᶠ X : ℝ in Filter.atTop, c₁ * (1 + d * Real.log X) ≤ c₂ * X ^ a := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  have hlog := (isLittleO_log_rpow_atTop ha).def (c := c₂ / (2 * c₁ * (d + 1))) (by positivity)
  have h3 := (tendsto_rpow_atTop ha).eventually_ge_atTop (2 * c₁ / c₂)
  filter_upwards [hlog, h3, Filter.eventually_ge_atTop 1] with X hX hX3 hX1
  have hXa : 0 ≤ X ^ a := Real.rpow_nonneg (by linarith) a
  rw [Real.norm_of_nonneg (Real.log_nonneg hX1), Real.norm_of_nonneg hXa] at hX
  have hc1 : c₁ ≤ c₂ / 2 * X ^ a := by
    have := (div_le_iff₀ h2).1 hX3
    linarith
  have hc2 : c₁ * (d * Real.log X) ≤ c₂ / 2 * X ^ a := by
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    calc c₁ * (d * Real.log X)
        ≤ c₁ * (d * (c₂ / (2 * c₁ * (d + 1)) * X ^ a)) := by gcongr
      _ = c₂ / 2 * X ^ a * (d / (d + 1)) := by field_simp
      _ ≤ c₂ / 2 * X ^ a * 1 := by
          gcongr
          rw [div_le_one hd]
          linarith
      _ = _ := mul_one _
  nlinarith

theorem two_mul_mod_lt_iff (n p j : ℕ) (hp : 0 < p) :
    2 * (n % p ^ j) < p ^ j ↔ Int.fract ((n : ℝ) / (p : ℝ) ^ j) < 1 / 2 := by
  have hq : (0 : ℝ) < (p : ℝ) ^ j := by positivity
  have h := Int.fract_div_natCast_eq_div_natCast_mod (k := ℝ) (m := n) (n := p ^ j)
  push_cast at h
  rw [h, div_lt_iff₀ hq]
  generalize n % p ^ j = r
  constructor
  · intro h2
    have : (2 * r : ℝ) < (p : ℝ) ^ j := by exact_mod_cast h2
    linarith
  · intro h2
    have : (2 * r : ℝ) < (p : ℝ) ^ j := by linarith
    exact_mod_cast this

theorem coeffBoundsQ (A d p : ℕ) (hA : 0 < A) (g : ℕ → ℤ) (H : ℝ) (hH : ∑ j ∈ range d, |(g j : ℝ)| ≤ H)
    (hpH : 8 * A * H ≤ p) (hH1 : 1 ≤ H) (j₁ : ℕ) (hj₁ : 1 ≤ j₁ ∧ j₁ < d) (hg : g j₁ ≠ 0)
    (hmin : ∀ j, 1 ≤ j → j < j₁ → g j = 0) :
    (A : ℝ) / (p : ℝ) ^ j₁ ≤ 2 * |digitAQ A d p g| ∧ 2 * |digitAQ A d p g| ≤ 2 * A * H / p := by
  have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hP : (8 : ℝ) ≤ p := by nlinarith
  have hPpos : (0 : ℝ) < p := by linarith
  have hP1 : (1 : ℝ) ≤ p := by linarith
  have hPj : (0 : ℝ) < (p : ℝ) ^ j₁ := by positivity
  have hsub : Ico 1 d ⊆ range d := by
    intro x hx
    simp only [mem_Ico, mem_range] at hx ⊢
    omega
  have hHnn : ∀ j ∈ range d, 0 ≤ |(g j : ℝ)| := fun _ _ => abs_nonneg _
  have hsumH : ∑ j ∈ Ico 1 d, |(g j : ℝ)| ≤ H :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ => hHnn j hj).trans hH
  constructor
  · -- lower bound
    have hmem : j₁ ∈ Ico 1 d := by simp only [mem_Ico]; omega
    have hsplit := Finset.add_sum_erase (Ico 1 d) (fun j => (g j : ℝ) * ((A : ℝ) / (p : ℝ) ^ j)) hmem
    have hrest : |∑ j ∈ (Ico 1 d).erase j₁, (g j : ℝ) * ((A : ℝ) / (p : ℝ) ^ j)| ≤
        (A : ℝ) * H / (p : ℝ) ^ (j₁ + 1) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j ∈ (Ico 1 d).erase j₁,
          |(g j : ℝ) * ((A : ℝ) / (p : ℝ) ^ j)| ≤ |(g j : ℝ)| * ((A : ℝ) / (p : ℝ) ^ (j₁ + 1)) := by
        intro j hj
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (A : ℝ) / (p : ℝ) ^ j)]
        by_cases hgj : g j = 0
        · simp [hgj]
        · have hj' : j₁ + 1 ≤ j := by
            have hne : j ≠ j₁ := (Finset.mem_erase.1 hj).1
            have h1 : 1 ≤ j := (Finset.mem_Ico.1 (Finset.mem_erase.1 hj).2).1
            by_contra hlt
            exact hgj (hmin j h1 (by omega))
          gcongr
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      have : ∑ j ∈ (Ico 1 d).erase j₁, |(g j : ℝ)| ≤ H :=
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          fun j _ _ => abs_nonneg _).trans hsumH
      calc _ ≤ H * ((A : ℝ) / (p : ℝ) ^ (j₁ + 1)) := by gcongr
        _ = _ := by ring
    unfold digitAQ
    rw [← hsplit]
    have hgj1 : (1 : ℝ) ≤ |(g j₁ : ℝ)| := by
      have := Int.one_le_abs hg
      exact_mod_cast this
    have hmain : (A : ℝ) / (p : ℝ) ^ j₁ - (A : ℝ) * H / (p : ℝ) ^ (j₁ + 1) ≤
        |(g j₁ : ℝ) * ((A : ℝ) / (p : ℝ) ^ j₁)| - (A : ℝ) * H / (p : ℝ) ^ (j₁ + 1) := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (A : ℝ) / (p : ℝ) ^ j₁)]
      have : (A : ℝ) / (p : ℝ) ^ j₁ ≤ |(g j₁ : ℝ)| * ((A : ℝ) / (p : ℝ) ^ j₁) := by
        nlinarith [(by positivity : (0 : ℝ) < (A : ℝ) / (p : ℝ) ^ j₁)]
      linarith
    have habs := abs_sub_abs_le_abs_sub ((g j₁ : ℝ) * ((A : ℝ) / (p : ℝ) ^ j₁))
      (-∑ j ∈ (Ico 1 d).erase j₁, (g j : ℝ) * ((A : ℝ) / (p : ℝ) ^ j))
    have habs2 : |(g j₁ : ℝ) * ((A : ℝ) / (p : ℝ) ^ j₁)| - (A : ℝ) * H / (p : ℝ) ^ (j₁ + 1) ≤
        |(g j₁ : ℝ) * ((A : ℝ) / (p : ℝ) ^ j₁) + ∑ j ∈ (Ico 1 d).erase j₁, (g j : ℝ) * ((A : ℝ) / (p : ℝ) ^ j)| := by
      have := abs_sub_abs_le_abs_sub ((g j₁ : ℝ) * ((A : ℝ) / (p : ℝ) ^ j₁))
        (-∑ j ∈ (Ico 1 d).erase j₁, (g j : ℝ) * ((A : ℝ) / (p : ℝ) ^ j))
      rw [abs_neg, sub_neg_eq_add] at this
      linarith
    have hq : (A : ℝ) * H / (p : ℝ) ^ (j₁ + 1) ≤ ((A : ℝ) / 2) / (p : ℝ) ^ j₁ := by
      rw [pow_succ, div_le_div_iff₀ (by positivity) hPj]
      have h6 : 2 * H ≤ p := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ A * (p : ℝ) ^ j₁)]
    have : (A : ℝ) / (p : ℝ) ^ j₁ = ((A : ℝ) / 2) / (p : ℝ) ^ j₁ + ((A : ℝ) / 2) / (p : ℝ) ^ j₁ := by ring
    linarith
  · -- upper bound
    unfold digitAQ
    have : |∑ j ∈ Ico 1 d, (g j : ℝ) * ((A : ℝ) / (p : ℝ) ^ j)| ≤ (A : ℝ) * H / p := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j ∈ Ico 1 d,
          |(g j : ℝ) * ((A : ℝ) / (p : ℝ) ^ j)| ≤ |(g j : ℝ)| * ((A : ℝ) / (p : ℝ)) := by
        intro j hj
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (A : ℝ) / (p : ℝ) ^ j)]
        have hj1 : j ≠ 0 := by have := (Finset.mem_Ico.1 hj).1; omega
        gcongr
        exact le_self_pow₀ hP1 hj1
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul]
      calc _ ≤ H * ((A : ℝ) / (p : ℝ)) := by gcongr
        _ = _ := by ring
    have h2 : 2 * ((A : ℝ) * H / (p : ℝ)) = 2 * A * H / p := by ring
    linarith

theorem quadBoundQ {A A' B ε X η H : ℝ} (hA : 1 ≤ A) {d j₁ p N L : ℕ} (hε : 0 < ε) (hp2 : 2 ≤ p)
    (hj : j₁ + 1 ≤ d) (hX : 1 ≤ X) (hpX : (p : ℝ) ≤ X)
    (hA1 : (A : ℝ) / (p : ℝ) ^ j₁ ≤ 2 * |A'|) (hA2 : 2 * |A'| ≤ 2 * A * H / p) (hA3 : 2 * |A'| ≤ 1 / 4)
    (hpow : (p : ℝ) ^ (d + 1) ≤ X ^ (2 - η)) (hL : X / (7 * p) ≤ L)
    (hE3 : 288 * A * H * (1 + d * Real.log X) ≤ ε ^ 2 * p)
    (hE4 : 7056 * (1 + d * Real.log X) * X ^ (2 - η) ≤ ε ^ 2 * X ^ 2) :
    ‖∑ b ∈ Ico N (N + L), e (A' * (b : ℝ) ^ 2 + B * b)‖ ≤ ε * L := by
  have hP : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hPpos : (0 : ℝ) < p := by linarith
  have hPj : (0 : ℝ) < (p : ℝ) ^ j₁ := by positivity
  have hAne : A' ≠ 0 := by
    intro h0
    rw [h0] at hA1
    simp at hA1
    have : 0 < (A : ℝ) / (p : ℝ) ^ j₁ := by positivity
    linarith
  have hq := norm_sum_e_quadratic_le A' B N L hAne hA3
  have hlam : 0 < 2 * |A'| := by have := abs_pos.2 hAne; positivity
  set lam := 2 * |A'| with hlamdef
  set Q := 1 + (d : ℝ) * Real.log X with hQdef
  have hlogp : Real.log p ≤ Real.log X := Real.log_le_log hPpos hpX
  have hlogp0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hQ0 : 0 ≤ Q := by
    have : 0 ≤ Real.log X := hlogp0.trans hlogp
    positivity
  have hinv : 1 / lam ≤ (p : ℝ) ^ j₁ := by
    rw [div_le_iff₀ hlam]
    have := (div_le_iff₀ hPj).1 hA1
    nlinarith
  have hinv1 : 1 ≤ 1 / lam := by
    rw [le_div_iff₀ hlam]; linarith
  have hlog : Real.log (1 / lam) ≤ d * Real.log X := by
    calc Real.log (1 / lam) ≤ Real.log ((p : ℝ) ^ j₁) := Real.log_le_log (by positivity) hinv
      _ = j₁ * Real.log p := by rw [Real.log_pow]
      _ ≤ d * Real.log p := by
          have : (j₁ : ℝ) ≤ d := by exact_mod_cast (by omega : j₁ ≤ d)
          exact mul_le_mul_of_nonneg_right this hlogp0
      _ ≤ d * Real.log X := mul_le_mul_of_nonneg_left hlogp hd0
  have hw : 1 + Real.log (1 / lam) ≤ Q := by rw [hQdef]; linarith
  have hw0 : 0 ≤ 1 + Real.log (1 / lam) := by
    have := Real.log_nonneg hinv1; linarith
  have ha : lam * (1 + Real.log (1 / lam)) ≤ (2 * A * H / p) * Q :=
    mul_le_mul hA2 hw hw0 (by linarith)
  have hb : (1 + Real.log (1 / lam)) / lam ≤ Q * (p : ℝ) ^ j₁ := by
    rw [div_eq_mul_one_div]
    exact mul_le_mul hw hinv (by positivity) hQ0
  have hsa : √(lam * (1 + Real.log (1 / lam))) ≤ ε / 12 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ha.trans ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hPpos]
    have : (ε / 12) ^ 2 = ε ^ 2 / 144 := by ring
    rw [this]
    linarith
  have hy : ε * X / (84 * p) ≤ ε * L / 12 := by
    have : ε * X / (84 * p) = ε / 12 * (X / (7 * p)) := by field_simp; ring
    rw [this]
    have : ε * L / 12 = ε / 12 * L := by ring
    rw [this]
    gcongr
  have hpp : (p : ℝ) ^ j₁ * (p : ℝ) ^ 2 ≤ X ^ (2 - η) := by
    rw [← pow_add]
    refine le_trans ?_ hpow
    exact pow_le_pow_right₀ (by linarith) (by omega)
  have hkey : Q * (p : ℝ) ^ j₁ ≤ (ε * X / (84 * p)) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    calc Q * (p : ℝ) ^ j₁ * (84 * p) ^ 2 = 7056 * Q * ((p : ℝ) ^ j₁ * (p : ℝ) ^ 2) := by ring
      _ ≤ 7056 * Q * X ^ (2 - η) := by gcongr
      _ ≤ ε ^ 2 * X ^ 2 := by linarith
      _ = (ε * X) ^ 2 := by ring
  have hsb : √((1 + Real.log (1 / lam)) / lam) ≤ ε * L / 12 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, hb.trans (hkey.trans ?_)⟩
    exact pow_le_pow_left₀ (by positivity) hy 2
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have := mul_le_mul_of_nonneg_left hsa hL0
  calc _ ≤ _ := hq
    _ ≤ 6 * (L * (ε / 12) + ε * L / 12) := by gcongr
    _ = ε * L := by ring

theorem norm_sum_e_digitPhase_le_quad (A B C : ℕ) (hA : 0 < A) (d : ℕ) (h : Fin d → ℤ) (hh : h ≠ 0)
    {ε δ₀ η : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ₀) (hη : 0 < η) :
    ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ p : ℕ, p.Prime → X ^ δ₀ ≤ p → (p : ℝ) ≤ X ^ (1 / 2 - η) →
      (p : ℝ) ^ (d + 1) ≤ X ^ (2 - η) →
      ∀ t₀ S L : ℕ, ¬ p ∣ 2 * A * t₀ + B → X / (7 * p) ≤ L →
        ‖∑ s ∈ Ico S (S + L), e (digitPhaseQ A B C d p t₀ h s)‖ ≤ ε * L := by
  have hd : 0 < d := by
    by_contra hcon
    have : d = 0 := by omega
    subst this
    exact hh (funext fun i => i.elim0)
  set g := digitCoeff d h with hg
  obtain ⟨j₀, hj₀, hgj₀⟩ : ∃ j, j < d ∧ g j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hh
    funext i
    have := hcon i i.2
    simpa [g, digitCoeff, i.2] using this
  set H : ℝ := ∑ j ∈ range d, |(g j : ℝ)| with hHdef
  have hgH : ∀ j ∈ range d, |(g j : ℝ)| ≤ H := fun j hj =>
    Finset.single_le_sum (f := fun j => |(g j : ℝ)|) (fun _ _ => abs_nonneg _) hj
  have hH1 : 1 ≤ H := by
    have h1 : (1 : ℝ) ≤ |(g j₀ : ℝ)| := by
      have := Int.one_le_abs hgj₀
      exact_mod_cast this
    exact h1.trans (hgH j₀ (mem_range.2 hj₀))
  have hev : ∀ᶠ X : ℝ in Filter.atTop, 1 ≤ X ∧ 8 * A * H ≤ X ^ δ₀ ∧
      288 * A * H * (1 + d * Real.log X) ≤ ε ^ 2 * X ^ δ₀ ∧
      7056 * (1 + d * Real.log X) ≤ ε ^ 2 * X ^ η ∧ 7 ≤ 2 * ε * X ^ (2 * η) := by
    have e2 := (tendsto_rpow_atTop hδ₀).eventually_ge_atTop (8 * A * H)
    have e3 := eventuallyOneAddLogLe d (c₁ := 288 * A * H) (c₂ := ε ^ 2) (a := δ₀)
      (by positivity) (by positivity) hδ₀
    have e4 := eventuallyOneAddLogLe d (c₁ := 7056) (c₂ := ε ^ 2) (a := η)
      (by norm_num) (by positivity) hη
    have e5 := (tendsto_rpow_atTop (by linarith : 0 < 2 * η)).eventually_ge_atTop (7 / (2 * ε))
    filter_upwards [Filter.eventually_ge_atTop 1, e2, e3, e4, e5] with X h1 h2 h3 h4 h5
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [div_le_iff₀ (by positivity)] at h5
    linarith
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨X₀, fun X hX p hp h1 h2 h3 t₀ S L h4 hL => ?_⟩
  obtain ⟨hX1, hE2, hE3, hE4, hE5⟩ := hX₀ X hX
  have hXpos : 0 < X := by linarith
  have hp2 : 2 ≤ p := hp.two_le
  have hAR : (1 : ℝ) ≤ A := by exact_mod_cast hA
  have hP : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hPpos : (0 : ℝ) < p := by linarith
  have hpH : 8 * A * H ≤ p := hE2.trans h1
  have hpX : (p : ℝ) ≤ X := by
    refine h2.trans ?_
    have := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith : 1 / 2 - η ≤ 1)
    simpa using this
  rw [normSumDigitPhaseEqQ A B C d p t₀ h hd hPpos.ne' S L, ← hg]
  by_cases hcase : ∀ j, 1 ≤ j → j < d → g j = 0
  · have hA0 : digitAQ A d p g = 0 := Finset.sum_eq_zero fun j hj => by
      simp [hcase j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2]
    have hg0 : g 0 ≠ 0 := by
      by_cases hj0 : j₀ = 0
      · rwa [hj0] at hgj₀
      · exact absurd (hcase j₀ (by omega) hj₀) hgj₀
    have hB : digitBQ A B d p t₀ g = (((g 0 * (2 * A * t₀ + B) : ℤ)) : ℝ) / p := by
      unfold digitBQ
      rw [Finset.sum_eq_single_of_mem 0 (mem_range.2 hd)
        (fun j hj hj0 => by simp [hcase j (by omega) (mem_range.1 hj)])]
      push_cast
      field_simp
    rw [hA0, hB]
    simp only [zero_mul, zero_add]
    have hndvd : ¬ (p : ℤ) ∣ g 0 * (2 * A * t₀ + B) := by
      intro hdv
      have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      rcases hpp.dvd_or_dvd hdv with h5 | h5
      · have h6 : p ∣ (g 0).natAbs := Int.natCast_dvd.1 h5
        have h7 : p ≤ (g 0).natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 hg0) h6
        have h8 : (p : ℝ) ≤ |(g 0 : ℝ)| := by
          have : ((g 0).natAbs : ℝ) = |(g 0 : ℝ)| := by
            rw [Nat.cast_natAbs]; push_cast; rfl
          rw [← this]; exact_mod_cast h7
        have := hgH 0 (mem_range.2 hd)
        nlinarith
      · apply h4
        have : (p : ℤ) ∣ ((2 * A * t₀ + B : ℕ) : ℤ) := by push_cast; exact h5
        exact Int.natCast_dvd_natCast.1 this
    refine (linBound p hp _ hndvd S L).trans ?_
    have hp2' : (p : ℝ) ^ 2 ≤ X ^ (1 - 2 * η) := by
      calc (p : ℝ) ^ 2 ≤ (X ^ (1 / 2 - η)) ^ 2 := pow_le_pow_left₀ hPpos.le h2 2
        _ = X ^ (1 - 2 * η) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
          congr 1
          push_cast
          ring
    have hXe : X ^ (1 - 2 * η) * X ^ (2 * η) = X := by
      rw [← Real.rpow_add hXpos]; simp
    have h7 : 7 * (p : ℝ) ^ 2 ≤ 2 * ε * X := by
      have hn : 0 ≤ X ^ (1 - 2 * η) := Real.rpow_nonneg hXpos.le _
      calc 7 * (p : ℝ) ^ 2 ≤ 7 * X ^ (1 - 2 * η) := by linarith
        _ ≤ (2 * ε * X ^ (2 * η)) * X ^ (1 - 2 * η) := by nlinarith
        _ = 2 * ε * X := by rw [mul_assoc (2 * ε), mul_comm (X ^ (2 * η)), hXe]
    have : (p : ℝ) / 2 ≤ ε * (X / (7 * p)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    exact this.trans (mul_le_mul_of_nonneg_left hL hε.le)
  · push Not at hcase
    classical
    have hex : ∃ j, 1 ≤ j ∧ j < d ∧ g j ≠ 0 := by
      obtain ⟨j, a, b, c⟩ := hcase
      exact ⟨j, a, b, c⟩
    have hj₁ := Nat.find_spec hex
    have hmin : ∀ j, 1 ≤ j → j < Nat.find hex → g j = 0 := fun j h1 h2 => by
      by_contra hne
      exact Nat.find_min hex h2 ⟨h1, by have := hj₁.2.1; omega, hne⟩
    obtain ⟨hb1, hb2⟩ := coeffBoundsQ A d p hA g H le_rfl hpH hH1 (Nat.find hex)
      ⟨hj₁.1, hj₁.2.1⟩ hj₁.2.2 hmin
    have hA3 : 2 * |digitAQ A d p g| ≤ 1 / 4 := by
      refine hb2.trans ?_
      rw [div_le_iff₀ hPpos]
      linarith
    have hE4' : 7056 * (1 + d * Real.log X) * X ^ (2 - η) ≤ ε ^ 2 * X ^ 2 := by
      have hn : 0 ≤ X ^ (2 - η) := Real.rpow_nonneg hXpos.le _
      have hXe : X ^ η * X ^ (2 - η) = X ^ 2 := by
        rw [← Real.rpow_add hXpos]; norm_num [Real.rpow_two]
      calc 7056 * (1 + d * Real.log X) * X ^ (2 - η) ≤ ε ^ 2 * X ^ η * X ^ (2 - η) :=
            mul_le_mul_of_nonneg_right hE4 hn
        _ = ε ^ 2 * X ^ 2 := by rw [mul_assoc, hXe]
    exact quadBoundQ (by exact_mod_cast hA) hε hp2 (by have := hj₁.2.1; omega) hX1 hpX hb1 hb2 hA3 h3 hL
      (hE3.trans (mul_le_mul_of_nonneg_left h1 (by positivity))) hE4'

theorem card_no_carry_le_quad (A B C : ℕ) (hA : 0 < A) (d : ℕ) {ε δ₀ η : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ₀) (hη : 0 < η) :
    ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ p : ℕ, p.Prime → X ^ δ₀ ≤ p → (p : ℝ) ≤ X ^ (1 / 2 - η) →
      (p : ℝ) ^ (d + 1) ≤ X ^ (2 - η) →
      ∀ t₀ S L : ℕ, ¬ p ∣ 2 * A * t₀ + B → X / (7 * p) ≤ L →
        (((Ico S (S + L)).filter fun s =>
            ∀ j : Fin d, 2 * (quad A B C (t₀ + p * s) % p ^ ((j : ℕ) + 2)) < p ^ ((j : ℕ) + 2)).card : ℝ)
          ≤ ((1 / 2) ^ d + ε) * L := by
  obtain ⟨K, δ, hδ, hK, hbox⟩ := card_box_le d hε
  have key : ∀ᶠ X : ℝ in Filter.atTop, ∀ k ∈ K, ∀ p : ℕ, p.Prime → X ^ δ₀ ≤ p →
      (p : ℝ) ≤ X ^ (1 / 2 - η) → (p : ℝ) ^ (d + 1) ≤ X ^ (2 - η) →
      ∀ t₀ S L : ℕ, ¬ p ∣ 2 * A * t₀ + B → X / (7 * p) ≤ L →
        ‖∑ s ∈ Ico S (S + L), e (digitPhaseQ A B C d p t₀ k s)‖ ≤ δ * L := by
    refine (Filter.eventually_all_finset K).2 fun k hk => ?_
    obtain ⟨X₀, hX₀⟩ := norm_sum_e_digitPhase_le_quad A B C hA d k (hK k hk) hδ hδ₀ hη
    exact Filter.eventually_atTop.2 ⟨X₀, hX₀⟩
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 key
  refine ⟨X₀, fun X hX p hp h1 h2 h3 t₀ S L h4 h5 => ?_⟩
  have hb := hbox (Ico S (S + L)) (fun s j => (quad A B C (t₀ + p * s) : ℝ) / (p : ℝ) ^ ((j : ℕ) + 2))
    (fun k hk => by
      have := hX₀ X hX k hk p hp h1 h2 h3 t₀ S L h4 h5
      simpa [digitPhaseQ] using this)
  have hcard : (Ico S (S + L)).card = L := by simp
  have hfilter : (Ico S (S + L)).filter (fun s => ∀ j : Fin d,
      2 * (quad A B C (t₀ + p * s) % p ^ ((j : ℕ) + 2)) < p ^ ((j : ℕ) + 2)) =
      (Ico S (S + L)).filter (fun s => ∀ j : Fin d,
        Int.fract ((quad A B C (t₀ + p * s) : ℝ) / (p : ℝ) ^ ((j : ℕ) + 2)) < 1 / 2) := by
    refine Finset.filter_congr fun s _ => ?_
    exact forall_congr' fun j => two_mul_mod_lt_iff _ _ _ hp.pos
  rw [hfilter]
  rw [hcard] at hb
  exact_mod_cast hb

end Erdos727

end
