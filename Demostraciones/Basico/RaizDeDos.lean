module

/-!
# La raíz cuadrada de 2 es irracional

Enunciado en números naturales: **no existen `a, b` con `b > 0` y `a² = 2·b²`**.
(Si `√2 = a/b`, elevando al cuadrado `a² = 2b²`; por eso esto equivale a la
irracionalidad de `√2`.)

Prueba por *descenso infinito*: si `a² = 2b²`, entonces `a` es par, `a = 2c`,
de donde `b² = 2c²`; así `b` es par, `b = 2d`, y `c² = 2d²` con `d < b`.
Repetir eternamente es imposible: inducción fuerte sobre `b`.
-/

@[expose] public section

namespace Demostraciones

/-- Si `2 ∣ a²` entonces `2 ∣ a`. -/
theorem dos_dvd_de_cuadrado {a : Nat} (h : 2 ∣ a * a) : 2 ∣ a := by
  rw [Nat.dvd_iff_mod_eq_zero] at *
  rw [Nat.mul_mod] at h
  rcases Nat.mod_two_eq_zero_or_one a with h0 | h1
  · exact h0
  · rw [h1] at h
    contradiction

/-- **√2 es irracional** (versión en naturales). -/
theorem raiz_dos_irracional : ∀ b a : Nat, 0 < b → a * a ≠ 2 * (b * b) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hb h
    -- `a` es par: `a = 2c`
    obtain ⟨c, rfl⟩ := dos_dvd_de_cuadrado ⟨b * b, h⟩
    have h' : b * b = 2 * (c * c) := by grind
    -- `b` es par: `b = 2d`
    obtain ⟨d, rfl⟩ := dos_dvd_de_cuadrado ⟨c * c, h'⟩
    have h'' : c * c = 2 * (d * d) := by grind
    -- `(c, d)` es una solución más pequeña: contradicción con la hipótesis de inducción
    exact ih d (by omega) c (by omega) h''

end Demostraciones

end
