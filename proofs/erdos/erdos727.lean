module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Problema de Erdős #727, caso k = 2

¿Hay infinitos `n` con `((n+2)!)² ∣ (2n)!`? (Abierto; ver `docs/erdos727.md`.)

Aquí se demuestran, sin `sorry`, los resultados parciales:

1. `good_iff`: equivale a `((n+1)(n+2))² ∣ C(2n, n)`.
2. `prime_sq_le`: todo primo `p ∣ (n+1)(n+2)` cumple `p² ≤ 2n`
   (así que `n+1` y `n+2` son compuestos y "lisos").
3. `two_le_factorization_choose`: dos "acarreos" en base `p` dan `p² ∣ C(2n, n)`.
4. `good_iff_factorization`: criterio exacto con valoraciones `p`-ádicas (Kummer).
5. `good_of_squarefree`: criterio suficiente cuando `(n+1)(n+2)` es libre de cuadrados.
6. Casos concretos verificados por el núcleo: `good_208`, `good_458`.
-/

@[expose] public section

namespace Proofs.Erdos727

open Nat Finset

/-- `n` cumple la condición del problema para `k = 2`. -/
def Good (n : ℕ) : Prop := ((n + 2)!) ^ 2 ∣ (2 * n)!

/-- El enunciado (abierto) del problema para `k = 2`. -/
def Statement : Prop := {n : ℕ | Good n}.Infinite

/-- **Reducción**: `((n+2)!)² ∣ (2n)!` si y solo si `((n+1)(n+2))² ∣ C(2n, n)`. -/
theorem good_iff (n : ℕ) : Good n ↔ ((n + 1) * (n + 2)) ^ 2 ∣ (2 * n).choose n := by
  have h1 : (2 * n)! = (2 * n).choose n * (n ! * n !) := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at this
    rw [← this, mul_assoc]
  have h2 : ((n + 2)!) ^ 2 = ((n + 1) * (n + 2)) ^ 2 * (n ! * n !) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    ring
  unfold Good
  rw [h1, h2]
  exact Nat.mul_dvd_mul_iff_right (by positivity)

/-- **Condición necesaria**: si `n` es bueno, todo primo que divide a `(n+1)(n+2)`
cumple `p² ≤ 2n`. Motivo: los primos `p > √(2n)` dividen a `C(2n, n)` como mucho una vez. -/
theorem prime_sq_le {n p : ℕ} (hn : Good n) (hp : p.Prime) (hd : p ∣ (n + 1) * (n + 2)) :
    p ^ 2 ≤ 2 * n := by
  rw [good_iff] at hn
  have hC : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have h2 : p ^ 2 ∣ (2 * n).choose n := (pow_dvd_pow_of_dvd hd 2).trans hn
  rw [hp.pow_dvd_iff_le_factorization hC] at h2
  by_contra hlt
  have := Nat.factorization_choose_le_one (k := n) (show 2 * n < p ^ 2 by omega)
  omega

/-- Consecuencia: si `n ≥ 1` es bueno, `n + 1` no es primo. -/
theorem not_prime_succ {n : ℕ} (hn : Good n) : ¬ (n + 1).Prime := fun hp => by
  have := prime_sq_le hn hp (dvd_mul_right _ _)
  nlinarith

/-- Consecuencia: si `n` es bueno, `n + 2` no es primo. -/
theorem not_prime_add_two {n : ℕ} (hn : Good n) : ¬ (n + 2).Prime := fun hp => by
  have := prime_sq_le hn hp (dvd_mul_left _ _)
  nlinarith

/-- **Kummer con dos acarreos**: si al sumar `n + n` en base `p` hay acarreo en las
posiciones `i < j` (con `p^j ≤ 2n`), entonces `p² ∣ C(2n, n)`. -/
theorem two_le_factorization_choose {n p i j : ℕ} (hp : p.Prime) (hi : 1 ≤ i) (hij : i < j)
    (hj : p ^ j ≤ 2 * n) (ci : p ^ i ≤ 2 * (n % p ^ i)) (cj : p ^ j ≤ 2 * (n % p ^ j)) :
    p ^ 2 ∣ (2 * n).choose n := by
  have hC : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [hp.pow_dvd_iff_le_factorization hC,
    Nat.factorization_choose hp (show n ≤ 2 * n by omega) (Nat.lt_succ_self _)]
  have hjlog : j ≤ Nat.log p (2 * n) :=
    Nat.le_log_of_pow_le hp.one_lt hj
  have hsub : ({i, j} : Finset ℕ) ⊆
      {x ∈ Ico 1 (Nat.log p (2 * n)).succ | p ^ x ≤ n % p ^ x + (2 * n - n) % p ^ x} := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_Ico, show 2 * n - n = n by omega]
    rcases hx with rfl | rfl <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_pair hij.ne] at this
  exact this

/-- Primer acarreo si `p ∣ n + 1`: la última cifra de `n` en base `p` es `p − 1`. -/
theorem carry_one_of_dvd_succ {n p : ℕ} (hp : 2 ≤ p) (h : p ∣ n + 1) : p ≤ 2 * (n % p) := by
  have : n % p = p - 1 := by
    have h1 := Nat.mod_add_div n p
    obtain ⟨c, hc⟩ := h
    have : n % p < p := Nat.mod_lt _ (by omega)
    have h3 : (n % p + 1) % p = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hc, Nat.mul_mod_right]
    rcases Nat.lt_or_ge (n % p + 1) p with h4 | h4
    · rw [Nat.mod_eq_of_lt h4] at h3; omega
    · omega
  omega

/-- Primer acarreo si `p ∣ n + 2` y `p ≥ 4`: la última cifra es `p − 2`. -/
theorem carry_one_of_dvd_add_two {n p : ℕ} (hp : 4 ≤ p) (h : p ∣ n + 2) :
    p ≤ 2 * (n % p) := by
  have : n % p = p - 2 := by
    obtain ⟨c, hc⟩ := h
    have : n % p < p := Nat.mod_lt _ (by omega)
    have h3 : (n % p + 2) % p = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hc, Nat.mul_mod_right]
    rcases Nat.lt_or_ge (n % p + 2) p with h4 | h4
    · rw [Nat.mod_eq_of_lt h4] at h3; omega
    · rw [Nat.mod_eq_sub_mod h4, Nat.mod_eq_of_lt (by omega)] at h3; omega
  omega

/-- **Criterio exacto**: `n` es bueno si y solo si, para todo primo `p`,
`2 · v_p((n+1)(n+2)) ≤ v_p(C(2n, n))` (y `v_p(C(2n, n))` es el número de acarreos
al sumar `n + n` en base `p`, por el teorema de Kummer: `Nat.factorization_choose`). -/
theorem good_iff_factorization (n : ℕ) : Good n ↔
    ∀ p, 2 * ((n + 1) * (n + 2)).factorization p ≤ ((2 * n).choose n).factorization p := by
  have hC : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  have hm : ((n + 1) * (n + 2)) ^ 2 ≠ 0 := by positivity
  rw [good_iff, ← Nat.factorization_le_iff_dvd hm hC, Finsupp.le_def, Nat.factorization_pow]
  simp [mul_comm]

/-- **Criterio suficiente**: si `(n+1)(n+2)` es libre de cuadrados y cada primo `p` que lo
divide cumple `p² ∣ C(2n, n)` (p. ej. con dos acarreos, `two_le_factorization_choose`),
entonces `n` es bueno. -/
theorem good_of_squarefree {n : ℕ} (hsq : Squarefree ((n + 1) * (n + 2)))
    (h : ∀ p, p.Prime → p ∣ (n + 1) * (n + 2) → p ^ 2 ∣ (2 * n).choose n) : Good n := by
  have hC : (2 * n).choose n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [good_iff_factorization]
  intro p
  have hle := hsq.natFactorization_le_one p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ (n + 1) * (n + 2)
    · have := (hp.pow_dvd_iff_le_factorization hC).1 (h p hp hd)
      omega
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]; omega
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]; omega

/-! ## Casos concretos, comprobados por el núcleo de Lean -/

set_option maxRecDepth 20000 in
theorem good_208 : Good 208 := by unfold Good; decide

set_option maxRecDepth 20000 in
theorem good_458 : Good 458 := by unfold Good; decide

/-- `n = 1` no es bueno: `(3!)² = 36` no divide a `2! = 2`. -/
theorem not_good_1 : ¬ Good 1 := by unfold Good; decide

end Proofs.Erdos727

end
