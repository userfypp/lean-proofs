module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Desigualdades en los reales

Tácticas de Mathlib que automatizan mucho trabajo:
`nlinarith` (aritmética no lineal con pistas), `field_simp`, `positivity`.
-/

@[expose] public section

namespace Proofs

/-- **Desigualdad entre medias** (dos variables): `ab ≤ ((a+b)/2)²`.
    `nlinarith` encuentra la prueba con la pista `(a - b)² ≥ 0`. -/
theorem media_geometrica_le (a b : ℝ) : a * b ≤ ((a + b) / 2) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- Para `x > 0`: `x + 1/x ≥ 2`. -/
theorem x_mas_inverso (x : ℝ) (hx : 0 < x) : 2 ≤ x + 1 / x := by
  have h : x + 1 / x - 2 = (x - 1) ^ 2 / x := by
    field_simp
    ring
  have : 0 ≤ (x - 1) ^ 2 / x := by positivity
  linarith

end Proofs

end
