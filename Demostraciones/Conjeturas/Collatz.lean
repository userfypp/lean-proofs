module

/-!
# Comprobar ≠ demostrar: la conjetura de Collatz

Conjetura (abierta desde 1937): partiendo de cualquier `n ≥ 1` y aplicando
`n ↦ n/2` si es par, `n ↦ 3n+1` si es impar, siempre se llega a `1`.

Lean puede **verificar casos concretos** (aquí, todos los `n ≤ 1000`), pero eso
no es una demostración del caso general. El enunciado general se puede
escribir, pero nadie —humano o IA— sabe probarlo. Lo dejamos con `sorry`,
que Lean marca explícitamente como "prueba pendiente".
-/

@[expose] public section

namespace Demostraciones

def collatz (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- ¿Llega `n` a 1 en como mucho `fuel` pasos? (cálculo decidible) -/
def llegaAUno : (fuel : Nat) → Nat → Bool
  | 0,        n => n == 1
  | fuel + 1, n => n == 1 || llegaAUno fuel (collatz n)

/-- Verificado por cálculo: todo `1 ≤ n ≤ 1000` llega a 1 en ≤ 200 pasos. -/
theorem collatz_hasta_1000 :
    (List.range 1000).all (fun k => llegaAUno 200 (k + 1)) = true := by
  native_decide   -- confía en el código compilado: añade un axioma extra (ver `#print axioms`)

/-- El enunciado general. **Abierto**: `sorry` = "sin demostrar". -/
theorem conjetura_collatz (n : Nat) (hn : 1 ≤ n) : ∃ k, llegaAUno k n = true := by
  sorry

#print axioms collatz_hasta_1000
#print axioms conjetura_collatz   -- aparecerá `sorryAx`: Lean sabe que es trampa

end Demostraciones

end
