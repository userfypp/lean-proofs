module

/-!
# Sumas por inducción

Dos teoremas clásicos sobre sumas, probados por inducción.
Sirven para ver la anatomía de una prueba en Lean:

* `theorem nombre (hipótesis) : enunciado := by tácticas`
* Cada táctica transforma el *objetivo* (lo que queda por probar).
* Si el fichero compila, el núcleo (kernel) de Lean ha comprobado la prueba entera.
-/

@[expose] public section

namespace Demostraciones

/-- `suma n = 0 + 1 + 2 + ⋯ + n`, definida por recursión. -/
def suma : Nat → Nat
  | 0     => 0
  | n + 1 => suma n + (n + 1)

-- Comprobación numérica (esto NO es una prueba, solo un cálculo):
#eval suma 100   -- 5050

/-- **Fórmula de Gauss**: `2 · (0 + 1 + ⋯ + n) = n · (n + 1)`. -/
theorem gauss (n : Nat) : 2 * suma n = n * (n + 1) := by
  induction n with
  | zero => rfl                      -- caso base: 2 · 0 = 0 · 1, cierto por cálculo
  | succ n ih =>                     -- paso: suponemos `ih` para n, probamos para n+1
    simp only [suma]                 -- desplegamos la definición de `suma (n+1)`
    grind                            -- aritmética de anillos usando `ih`

/-- `impares n = 1 + 3 + 5 + ⋯ + (2n - 1)` (los `n` primeros impares). -/
def impares : Nat → Nat
  | 0     => 0
  | n + 1 => impares n + (2 * n + 1)

/-- La suma de los `n` primeros impares es `n²`. -/
theorem suma_impares (n : Nat) : impares n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [impares, ih]
    grind

end Demostraciones

end
