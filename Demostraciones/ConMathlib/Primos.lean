module

public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.NumberTheory.Real.Irrational
public import Demostraciones.Basico.Euclides

/-!
# Primos e irracionalidad con Mathlib

* Lo que en `Basico/Euclides.lean` nos costó unas 60 líneas, en Mathlib es un lema.
* **Puente**: nuestra `Primo` coincide con `Nat.Prime`, así que el Euclides
  "casero" vale también para la definición oficial.
-/

@[expose] public section

namespace Demostraciones

/-! ## Ya están en Mathlib -/

example (n : ℕ) : ∃ p, n ≤ p ∧ p.Prime := Nat.exists_infinite_primes n

example : {p : ℕ | p.Prime}.Infinite := Nat.infinite_setOfPred_prime

example : Irrational (Real.sqrt 2) := irrational_sqrt_two

/-! ## Puente entre nuestra definición y la de Mathlib -/

theorem primo_iff_prime (p : ℕ) : Primo p ↔ p.Prime := by
  rw [Nat.prime_def]
  rfl

/-- Nuestro Euclides hecho a mano, reformulado con el `Nat.Prime` oficial. -/
theorem infinitos_primos' (n : ℕ) : ∃ p, n < p ∧ p.Prime := by
  obtain ⟨p, hnp, hp⟩ := infinitos_primos n
  exact ⟨p, hnp, (primo_iff_prime p).mp hp⟩

end Demostraciones

end
