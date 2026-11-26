import Demostraciones.Basico.Sumas

/-!
# Un enunciado falso que Lean rechaza

`2 · (0 + 1 + ⋯ + n) = n²` es falso (para `n = 1`: `2 ≠ 1`). Este fichero **no**
forma parte de la biblioteca: está pensado para fallar. Pruébalo con:

    lake env lean Ejemplos/TeoremaFalso.lean
-/

open Demostraciones

theorem gauss_falso (n : Nat) : 2 * suma n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [suma]
    grind
