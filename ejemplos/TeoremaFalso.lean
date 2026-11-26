import LeanIaDemostraciones.P01_Basicos
open Demo
-- Enunciado FALSO: Lean debe rechazarlo
theorem gauss_mal (n : Nat) : 2 * suma n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [suma]
    grind
