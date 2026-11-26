module

/-!
# Teorema de Euclides: hay infinitos primos

Prueba "desde cero", sin Mathlib: definimos nosotros el factorial y la noción
de primo, y demostramos cada lema auxiliar.

Idea (Euclides, ~300 a. C.): dado `n`, el número `n! + 1` tiene algún divisor
primo `p`. Si fuera `p ≤ n`, entonces `p ∣ n!` y `p ∣ n! + 1`, luego `p ∣ 1`:
absurdo. Así que `p > n`.
-/

@[expose] public section

namespace Demostraciones

/-- Factorial. -/
def fact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

/-- Todo `m` entre `1` y `n` divide a `n!`. -/
theorem dvd_fact {m n : Nat} (h1 : 0 < m) (h2 : m ≤ n) : m ∣ fact n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : m ≤ n
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)
    · have : m = n + 1 := by omega
      subst this
      exact Nat.dvd_mul_right _ _

/-- Nuestra definición de número primo. -/
def Primo (p : Nat) : Prop := 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p

/-- Todo `n ≥ 2` tiene un divisor primo (inducción fuerte). -/
theorem existe_divisor_primo {n : Nat} (hn : 2 ≤ n) : ∃ p, Primo p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : Primo n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · -- `n` no es primo: tiene un divisor `m` distinto de `1` y de `n`.
      have : ∃ m, m ∣ n ∧ m ≠ 1 ∧ m ≠ n := by
        apply Classical.byContradiction
        intro hne
        apply hp
        refine ⟨hn, fun m hm => ?_⟩
        apply Classical.byContradiction
        intro h
        exact hne ⟨m, hm, by omega, by omega⟩
      obtain ⟨m, hmn, hm1, hmn'⟩ := this
      have hm0 : 0 < m := Nat.pos_of_dvd_of_pos hmn (by omega)
      have hmle : m ≤ n := Nat.le_of_dvd (by omega) hmn
      -- `m` es menor que `n`: aplicamos la hipótesis de inducción a `m`.
      obtain ⟨p, hp, hpm⟩ := ih m (by omega) (by omega)
      exact ⟨p, hp, Nat.dvd_trans hpm hmn⟩

/-- **Teorema de Euclides**: para todo `n` hay un primo mayor que `n`. -/
theorem infinitos_primos (n : Nat) : ∃ p, n < p ∧ Primo p := by
  have h2 : 2 ≤ fact n + 1 := by have := fact_pos n; omega
  obtain ⟨p, hp, hpd⟩ := existe_divisor_primo h2
  refine ⟨p, ?_, hp⟩
  apply Classical.byContradiction
  intro hle
  have hp2 := hp.1
  have hpf : p ∣ fact n := dvd_fact (by omega) (by omega)
  have hp1 : p ∣ 1 := (Nat.dvd_add_right hpf).mp hpd
  have := Nat.le_of_dvd (by decide) hp1
  omega

-- Lean puede decirnos de qué axiomas depende la prueba:
#print axioms infinitos_primos

end Demostraciones

end
