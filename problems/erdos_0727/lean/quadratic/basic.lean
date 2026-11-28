module

public import problems.erdos_0727.lean.family

/-!
# Quadratic families `n = A t² + B t + C`

Algebra shared by the k = 2 family `6t² + 11t + 3` and the k = 3 family `210t² + 391t + 179`.
-/
@[expose] public section

namespace Erdos727

/-- The quadratic `A t² + B t + C`. -/
def quad (A B C t : ℕ) : ℕ := A * t ^ 2 + B * t + C

theorem F_eq_quad : F = quad 6 11 3 := by
  funext t; rfl

theorem quad_sub (A B C t t' : ℕ) :
    (quad A B C t : ℤ) - quad A B C t' = ((t : ℤ) - t') * (A * (t + t') + B) := by
  unfold quad; push_cast; ring

theorem quad_sq (A B C t : ℕ) :
    4 * A * quad A B C t + B ^ 2 = (2 * A * t + B) ^ 2 + 4 * A * C := by
  unfold quad; ring

theorem quad_shift (A B C t₀ p s : ℕ) :
    quad A B C (t₀ + p * s) = A * p ^ 2 * s ^ 2 + (2 * A * t₀ + B) * p * s + quad A B C t₀ := by
  unfold quad; ring

theorem quad_strictMono {A B C : ℕ} (hA : 0 < A) : StrictMono (quad A B C) := by
  intro s t hst
  unfold quad
  have : s ^ 2 < t ^ 2 := Nat.pow_lt_pow_left hst (by norm_num)
  have h1 : A * s ^ 2 < A * t ^ 2 := Nat.mul_lt_mul_of_pos_left this hA
  have h2 : B * s ≤ B * t := Nat.mul_le_mul_left B hst.le
  omega

end Erdos727
