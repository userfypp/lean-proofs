module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Valuation bookkeeping and the Euler operator

`VGe p x m` says that `x : ℚ` is `0` or has `p`-adic valuation at least `m`. The Euler operator
`θ f = X · f'` acts on coefficients by `coeff n (θ f) = n · coeff n f` and is a derivation.
-/

@[expose] public section

namespace RiveraKthRoots

open PowerSeries Finset

set_option linter.unusedSectionVars false

variable (p : ℕ) [hp : Fact p.Prime]

/-- `x` is `0` or has `p`-adic valuation at least `m`. -/
def VGe (x : ℚ) (m : ℤ) : Prop := x = 0 ∨ m ≤ padicValRat p x

variable {p}

theorem VGe.zero (m : ℤ) : VGe p 0 m := Or.inl rfl

theorem VGe.mono {x : ℚ} {m m' : ℤ} (h : VGe p x m) (hm : m' ≤ m) : VGe p x m' :=
  h.imp id (fun h => le_trans hm h)

theorem VGe.add {x y : ℚ} {m : ℤ} (hx : VGe p x m) (hy : VGe p y m) : VGe p (x + y) m := by
  by_cases hxy : x + y = 0
  · exact Or.inl hxy
  right
  rcases hx with rfl | hx
  · rcases hy with rfl | hy
    · simp at hxy
    · simpa using hy
  rcases hy with rfl | hy
  · simpa using hx
  exact le_trans (le_min hx hy) (padicValRat.min_le_padicValRat_add hxy)

theorem VGe.neg {x : ℚ} {m : ℤ} (hx : VGe p x m) : VGe p (-x) m := by
  rcases hx with rfl | hx
  · simp [VGe]
  · right; rwa [padicValRat.neg]

theorem VGe.sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (m : ℤ) (h : ∀ i ∈ s, VGe p (f i) m) :
    VGe p (∑ i ∈ s, f i) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [VGe]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (by simp)).add (ih fun i hi => h i (by simp [hi]))

theorem VGe.mul {x y : ℚ} {m n : ℤ} (hx : VGe p x m) (hy : VGe p y n) : VGe p (x * y) (m + n) := by
  rcases hx with rfl | hx
  · simp [VGe]
  rcases hy with rfl | hy
  · simp [VGe]
  by_cases h0 : x = 0
  · simp [h0, VGe]
  by_cases h1 : y = 0
  · simp [h1, VGe]
  right
  rw [padicValRat.mul h0 h1]
  omega

theorem VGe.of_int (z : ℤ) : VGe p (z : ℚ) 0 := by
  by_cases hz : z = 0
  · simp [hz, VGe]
  right
  rw [padicValRat.of_int]
  exact_mod_cast Nat.zero_le _

/-- A nonzero term of valuation exactly `m` plus a term of valuation `≥ m + 1`. -/
theorem exact_add {x y : ℚ} {m : ℤ} (hx : x ≠ 0) (hv : padicValRat p x = m)
    (hy : VGe p y (m + 1)) : x + y ≠ 0 ∧ padicValRat p (x + y) = m := by
  rcases hy with rfl | hy
  · simpa using ⟨hx, hv⟩
  by_cases hy0 : y = 0
  · simpa [hy0] using ⟨hx, hv⟩
  have hxy : x + y ≠ 0 := by
    intro h
    have : y = -x := by linarith
    rw [this, padicValRat.neg] at hy
    omega
  refine ⟨hxy, ?_⟩
  rw [padicValRat.add_eq_of_lt hxy hx hy0 (by omega), hv]

/-- If one term of a finite sum has valuation exactly `m` and all others have valuation
`≥ m + 1`, the sum has valuation exactly `m`. -/
theorem exact_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℚ) (i₀ : ι) (hi₀ : i₀ ∈ s)
    {m : ℤ} (hx : f i₀ ≠ 0) (hv : padicValRat p (f i₀) = m)
    (hrest : ∀ i ∈ s, i ≠ i₀ → VGe p (f i) (m + 1)) :
    (∑ i ∈ s, f i) ≠ 0 ∧ padicValRat p (∑ i ∈ s, f i) = m := by
  rw [← Finset.add_sum_erase s f hi₀]
  exact exact_add hx hv (VGe.sum _ _ _ fun i hi => hrest i (Finset.mem_of_mem_erase hi)
    (Finset.ne_of_mem_erase hi))

/-- Division by a nonzero rational of valuation `w`. -/
theorem exact_div {x d : ℚ} {m w : ℤ} (hx : x ≠ 0) (hv : padicValRat p x = m) (hd : d ≠ 0)
    (hw : padicValRat p d = w) : x / d ≠ 0 ∧ padicValRat p (x / d) = m - w := by
  refine ⟨div_ne_zero hx hd, ?_⟩
  rw [padicValRat.div hx hd, hv, hw]

/-- The Euler operator `θ f = X · f'`. -/
noncomputable def theta (f : ℚ⟦X⟧) : ℚ⟦X⟧ := X * PowerSeries.derivative (R := ℚ) f

theorem coeff_theta (f : ℚ⟦X⟧) (n : ℕ) : coeff n (theta f) = n * coeff n f := by
  unfold theta
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

theorem theta_mul (f g : ℚ⟦X⟧) : theta (f * g) = theta f * g + f * theta g := by
  unfold theta
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- Series that agree in degrees `≤ D` give products that agree in degrees `≤ D`. -/
theorem coeff_mul_congr {P Q R : ℚ⟦X⟧} {D : ℕ} (h : ∀ i ≤ D, coeff i P = coeff i Q) :
    ∀ n ≤ D, coeff n (P * R) = coeff n (Q * R) := by
  intro n hn
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [mem_antidiagonal] at hx
  rw [h x.1 (by omega)]

end RiveraKthRoots

end
