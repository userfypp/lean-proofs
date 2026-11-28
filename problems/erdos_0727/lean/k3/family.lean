module

public import problems.erdos_0727.lean.k3.statement
public import problems.erdos_0727.lean.quadratic.basic
public import Mathlib.Tactic.LinearCombination

/-!
# Erdős #727, k = 3: the family `n = 210t² + 391t + 179`

* `family_succ`, `family_add_two`, `family_add_three`:
  `n + 1 = (6t+5)(35t+36)`, `n + 2 = (t+1)(210t+181)`, `n + 3 = (14t+13)(15t+14)`.
* `forms`: the six linear factors `a t + b`.
* The fixed primes are 2, 3, 5, 7, 29 and 41 (`420t + 391` is a unit combination of
  each form modulo these primes): `not_dvd_lin`. Every other prime is `≥ 43`.
* `sq_dvd_form`: if a prime `p ≥ 43` has `p² ∣ (n+1)(n+2)(n+3)`, then `p²` divides one form.
-/

@[expose] public section

namespace Erdos727.K3

open Nat

/-- The family of the `k = 3` argument. -/
def F (t : ℕ) : ℕ := 210 * t ^ 2 + 391 * t + 179

theorem F_eq_quad : F = quad 210 391 179 := by
  funext t; rfl

theorem family_succ (t : ℕ) : F t + 1 = (6 * t + 5) * (35 * t + 36) := by unfold F; ring

theorem family_add_two (t : ℕ) : F t + 2 = (t + 1) * (210 * t + 181) := by unfold F; ring

theorem family_add_three (t : ℕ) : F t + 3 = (14 * t + 13) * (15 * t + 14) := by unfold F; ring

/-- The six linear factors `a t + b` of `(F t + 1)(F t + 2)(F t + 3)`. -/
def forms : Finset (ℕ × ℕ) := {(6, 5), (35, 36), (1, 1), (210, 181), (14, 13), (15, 14)}

theorem mem_forms {a b : ℕ} : (a, b) ∈ forms ↔
    (a = 6 ∧ b = 5) ∨ (a = 35 ∧ b = 36) ∨ (a = 1 ∧ b = 1) ∨ (a = 210 ∧ b = 181) ∨
      (a = 14 ∧ b = 13) ∨ (a = 15 ∧ b = 14) := by
  simp [forms]

theorem dvd_of_lin {p x y c m n : ℕ} (hx : p ∣ x) (hy : p ∣ y) (e : m * x + c = n * y) :
    p ∣ c := by
  have h1 : p ∣ m * x := hx.mul_left m
  have h2 : p ∣ n * y := hy.mul_left n
  rw [← e] at h2
  exact (Nat.dvd_add_right h1).1 h2

theorem sq_dvd_of_not_dvd {p x y : ℕ} (hp : p.Prime) (h : p ^ 2 ∣ x * y) (hy : ¬ p ∣ y) :
    p ^ 2 ∣ x :=
  (Nat.Coprime.pow_left 2 ((hp.coprime_iff_not_dvd).2 hy)).dvd_of_dvd_mul_right h

/-- A prime `p ≥ 43` divides no divisor of `(2·3·5·7·29·41)³`. -/
theorem not_dvd_small {p c : ℕ} (hp : p.Prime) (h43 : 43 ≤ p)
    (hc : c ∣ (2 * 3 * 5 * 7 * 29 * 41) ^ 3) : ¬ p ∣ c := fun hd => by
  have h := hp.dvd_of_dvd_pow (hd.trans hc)
  simp only [hp.dvd_mul] at h
  rcases h with ((((h | h) | h) | h) | h) | h <;>
    have := Nat.le_of_dvd (by norm_num) h <;> omega

theorem exists_form_of_dvd {p t : ℕ} (hp : p.Prime) (h : p ∣ (F t + 1) * (F t + 2) * (F t + 3)) :
    ∃ ab ∈ forms, p ∣ ab.1 * t + ab.2 := by
  rw [family_succ, family_add_two, family_add_three] at h
  simp only [hp.dvd_mul] at h
  rcases h with ((h | h) | (h | h)) | (h | h)
  · exact ⟨(6, 5), by simp [forms], by simpa using h⟩
  · exact ⟨(35, 36), by simp [forms], by simpa using h⟩
  · exact ⟨(1, 1), by simp [forms], by simpa using h⟩
  · exact ⟨(210, 181), by simp [forms], by simpa using h⟩
  · exact ⟨(14, 13), by simp [forms], by simpa using h⟩
  · exact ⟨(15, 14), by simp [forms], by simpa using h⟩

theorem dvd_prod_of_form {p a b t : ℕ} (hab : (a, b) ∈ forms) (h : p ∣ a * t + b) :
    p ∣ (F t + 1) * (F t + 2) * (F t + 3) := by
  rw [family_succ, family_add_two, family_add_three]
  rw [mem_forms] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (((h.mul_right _).mul_right _).mul_right _)
  · exact (((h.mul_left _).mul_right _).mul_right _)
  · simp only [one_mul] at h
    exact (((h.mul_right _).mul_left _).mul_right _)
  · exact (((h.mul_left _).mul_left _).mul_right _)
  · exact ((h.mul_right _).mul_left _)
  · exact ((h.mul_left _).mul_left _)

/-- A prime `p ≥ 43` divides no leading coefficient (each divides `210`). -/
theorem not_dvd_leading {p a b : ℕ} (hp : p.Prime) (h43 : 43 ≤ p) (h : (a, b) ∈ forms) :
    ¬ p ∣ a := by
  apply not_dvd_small hp h43
  rw [mem_forms] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num

/-- `420 t + 391` is coprime to every form at primes `≥ 43`. -/
theorem not_dvd_lin {p a b t : ℕ} (hp : p.Prime) (h43 : 43 ≤ p) (hab : (a, b) ∈ forms)
    (h : p ∣ a * t + b) : ¬ p ∣ 420 * t + 391 := fun h' => by
  rw [mem_forms] at hab
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact not_dvd_small hp h43 (c := 41) (by norm_num)
      (dvd_of_lin (m := 70) (n := 1) h h' (by ring))
  · exact not_dvd_small hp h43 (c := 41) (by norm_num)
      (dvd_of_lin (m := 1) (n := 12) h' h (by ring))
  · exact not_dvd_small hp h43 (c := 29) (by norm_num)
      (dvd_of_lin (m := 1) (n := 420) h' h (by ring))
  · exact not_dvd_small hp h43 (c := 29) (by norm_num)
      (dvd_of_lin (m := 2) (n := 1) h h' (by ring))
  · exact not_dvd_small hp h43 (c := 1) (by norm_num)
      (dvd_of_lin (m := 30) (n := 1) h h' (by ring))
  · exact not_dvd_small hp h43 (c := 1) (by norm_num)
      (dvd_of_lin (m := 1) (n := 28) h' h (by ring))

theorem sq_dvd_form {p t : ℕ} (hp : p.Prime) (h43 : 43 ≤ p)
    (h : p ^ 2 ∣ (F t + 1) * (F t + 2) * (F t + 3)) : ∃ ab ∈ forms, p ^ 2 ∣ ab.1 * t + ab.2 := by
  have small : ∀ c : ℕ, c ∣ (2 * 3 * 5 * 7 * 29 * 41) ^ 3 → p ∣ c → False :=
    fun c hc hd => not_dvd_small hp h43 hc hd
  have hp1 : p ∣ (F t + 1) * (F t + 2) * (F t + 3) := (dvd_pow_self p two_ne_zero).trans h
  rw [family_succ, family_add_two, family_add_three] at h hp1
  have n12 : ¬ (p ∣ 6 * t + 5 ∧ p ∣ 35 * t + 36) := fun ⟨a, b⟩ =>
    small 41 (by norm_num) (dvd_of_lin (m := 35) (n := 6) a b (by ring))
  have n13 : ¬ (p ∣ 6 * t + 5 ∧ p ∣ t + 1) := fun ⟨a, b⟩ =>
    small 1 (by norm_num) (dvd_of_lin (m := 1) (n := 6) a b (by ring))
  have n14 : ¬ (p ∣ 6 * t + 5 ∧ p ∣ 210 * t + 181) := fun ⟨a, b⟩ =>
    small 36 (by norm_num) (dvd_of_lin (m := 210) (n := 6) a b (by ring))
  have n15 : ¬ (p ∣ 6 * t + 5 ∧ p ∣ 14 * t + 13) := fun ⟨a, b⟩ =>
    small 8 (by norm_num) (dvd_of_lin (m := 14) (n := 6) a b (by ring))
  have n16 : ¬ (p ∣ 6 * t + 5 ∧ p ∣ 15 * t + 14) := fun ⟨a, b⟩ =>
    small 9 (by norm_num) (dvd_of_lin (m := 15) (n := 6) a b (by ring))
  have n23 : ¬ (p ∣ 35 * t + 36 ∧ p ∣ t + 1) := fun ⟨a, b⟩ =>
    small 1 (by norm_num) (dvd_of_lin (m := 35) (n := 1) b a (by ring))
  have n24 : ¬ (p ∣ 35 * t + 36 ∧ p ∣ 210 * t + 181) := fun ⟨a, b⟩ =>
    small 1225 (by norm_num) (dvd_of_lin (m := 35) (n := 210) b a (by ring))
  have n25 : ¬ (p ∣ 35 * t + 36 ∧ p ∣ 14 * t + 13) := fun ⟨a, b⟩ =>
    small 49 (by norm_num) (dvd_of_lin (m := 35) (n := 14) b a (by ring))
  have n26 : ¬ (p ∣ 35 * t + 36 ∧ p ∣ 15 * t + 14) := fun ⟨a, b⟩ =>
    small 50 (by norm_num) (dvd_of_lin (m := 35) (n := 15) b a (by ring))
  have n34 : ¬ (p ∣ t + 1 ∧ p ∣ 210 * t + 181) := fun ⟨a, b⟩ =>
    small 29 (by norm_num) (dvd_of_lin (m := 1) (n := 210) b a (by ring))
  have n35 : ¬ (p ∣ t + 1 ∧ p ∣ 14 * t + 13) := fun ⟨a, b⟩ =>
    small 1 (by norm_num) (dvd_of_lin (m := 1) (n := 14) b a (by ring))
  have n36 : ¬ (p ∣ t + 1 ∧ p ∣ 15 * t + 14) := fun ⟨a, b⟩ =>
    small 1 (by norm_num) (dvd_of_lin (m := 1) (n := 15) b a (by ring))
  have n45 : ¬ (p ∣ 210 * t + 181 ∧ p ∣ 14 * t + 13) := fun ⟨a, b⟩ =>
    small 196 (by norm_num) (dvd_of_lin (m := 14) (n := 210) a b (by ring))
  have n46 : ¬ (p ∣ 210 * t + 181 ∧ p ∣ 15 * t + 14) := fun ⟨a, b⟩ =>
    small 225 (by norm_num) (dvd_of_lin (m := 15) (n := 210) a b (by ring))
  have n56 : ¬ (p ∣ 14 * t + 13 ∧ p ∣ 15 * t + 14) := fun ⟨a, b⟩ =>
    small 1 (by norm_num) (dvd_of_lin (m := 15) (n := 14) a b (by ring))
  simp only [hp.dvd_mul] at hp1
  rcases hp1 with ((hi | hi) | (hi | hi)) | (hi | hi)
  · -- p ∣ 6 * t + 5
    have h' : p ^ 2 ∣ (6 * t + 5) * ((35 * t + 36) * ((t + 1) * ((210 * t + 181) * ((14 * t + 13) * ((15 * t + 14)))))) := by
      have e : (6 * t + 5) * (35 * t + 36) * ((t + 1) * (210 * t + 181)) * ((14 * t + 13) * (15 * t + 14)) = (6 * t + 5) * ((35 * t + 36) * ((t + 1) * ((210 * t + 181) * ((14 * t + 13) * ((15 * t + 14)))))) := by ring
      rwa [e] at h
    have hR : ¬ p ∣ (35 * t + 36) * ((t + 1) * ((210 * t + 181) * ((14 * t + 13) * ((15 * t + 14))))) := by
      simp only [hp.dvd_mul, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x; exact n12 ⟨hi, x⟩
      · intro x; exact n13 ⟨hi, x⟩
      · intro x; exact n14 ⟨hi, x⟩
      · intro x; exact n15 ⟨hi, x⟩
      · intro x; exact n16 ⟨hi, x⟩
    exact ⟨(6, 5), by simp [forms], by simpa using sq_dvd_of_not_dvd hp h' hR⟩
  · -- p ∣ 35 * t + 36
    have h' : p ^ 2 ∣ (35 * t + 36) * ((6 * t + 5) * ((t + 1) * ((210 * t + 181) * ((14 * t + 13) * ((15 * t + 14)))))) := by
      have e : (6 * t + 5) * (35 * t + 36) * ((t + 1) * (210 * t + 181)) * ((14 * t + 13) * (15 * t + 14)) = (35 * t + 36) * ((6 * t + 5) * ((t + 1) * ((210 * t + 181) * ((14 * t + 13) * ((15 * t + 14)))))) := by ring
      rwa [e] at h
    have hR : ¬ p ∣ (6 * t + 5) * ((t + 1) * ((210 * t + 181) * ((14 * t + 13) * ((15 * t + 14))))) := by
      simp only [hp.dvd_mul, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x; exact n12 ⟨x, hi⟩
      · intro x; exact n23 ⟨hi, x⟩
      · intro x; exact n24 ⟨hi, x⟩
      · intro x; exact n25 ⟨hi, x⟩
      · intro x; exact n26 ⟨hi, x⟩
    exact ⟨(35, 36), by simp [forms], by simpa using sq_dvd_of_not_dvd hp h' hR⟩
  · -- p ∣ t + 1
    have h' : p ^ 2 ∣ (t + 1) * ((6 * t + 5) * ((35 * t + 36) * ((210 * t + 181) * ((14 * t + 13) * ((15 * t + 14)))))) := by
      have e : (6 * t + 5) * (35 * t + 36) * ((t + 1) * (210 * t + 181)) * ((14 * t + 13) * (15 * t + 14)) = (t + 1) * ((6 * t + 5) * ((35 * t + 36) * ((210 * t + 181) * ((14 * t + 13) * ((15 * t + 14)))))) := by ring
      rwa [e] at h
    have hR : ¬ p ∣ (6 * t + 5) * ((35 * t + 36) * ((210 * t + 181) * ((14 * t + 13) * ((15 * t + 14))))) := by
      simp only [hp.dvd_mul, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x; exact n13 ⟨x, hi⟩
      · intro x; exact n23 ⟨x, hi⟩
      · intro x; exact n34 ⟨hi, x⟩
      · intro x; exact n35 ⟨hi, x⟩
      · intro x; exact n36 ⟨hi, x⟩
    exact ⟨(1, 1), by simp [forms], by simpa using sq_dvd_of_not_dvd hp h' hR⟩
  · -- p ∣ 210 * t + 181
    have h' : p ^ 2 ∣ (210 * t + 181) * ((6 * t + 5) * ((35 * t + 36) * ((t + 1) * ((14 * t + 13) * ((15 * t + 14)))))) := by
      have e : (6 * t + 5) * (35 * t + 36) * ((t + 1) * (210 * t + 181)) * ((14 * t + 13) * (15 * t + 14)) = (210 * t + 181) * ((6 * t + 5) * ((35 * t + 36) * ((t + 1) * ((14 * t + 13) * ((15 * t + 14)))))) := by ring
      rwa [e] at h
    have hR : ¬ p ∣ (6 * t + 5) * ((35 * t + 36) * ((t + 1) * ((14 * t + 13) * ((15 * t + 14))))) := by
      simp only [hp.dvd_mul, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x; exact n14 ⟨x, hi⟩
      · intro x; exact n24 ⟨x, hi⟩
      · intro x; exact n34 ⟨x, hi⟩
      · intro x; exact n45 ⟨hi, x⟩
      · intro x; exact n46 ⟨hi, x⟩
    exact ⟨(210, 181), by simp [forms], by simpa using sq_dvd_of_not_dvd hp h' hR⟩
  · -- p ∣ 14 * t + 13
    have h' : p ^ 2 ∣ (14 * t + 13) * ((6 * t + 5) * ((35 * t + 36) * ((t + 1) * ((210 * t + 181) * ((15 * t + 14)))))) := by
      have e : (6 * t + 5) * (35 * t + 36) * ((t + 1) * (210 * t + 181)) * ((14 * t + 13) * (15 * t + 14)) = (14 * t + 13) * ((6 * t + 5) * ((35 * t + 36) * ((t + 1) * ((210 * t + 181) * ((15 * t + 14)))))) := by ring
      rwa [e] at h
    have hR : ¬ p ∣ (6 * t + 5) * ((35 * t + 36) * ((t + 1) * ((210 * t + 181) * ((15 * t + 14))))) := by
      simp only [hp.dvd_mul, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x; exact n15 ⟨x, hi⟩
      · intro x; exact n25 ⟨x, hi⟩
      · intro x; exact n35 ⟨x, hi⟩
      · intro x; exact n45 ⟨x, hi⟩
      · intro x; exact n56 ⟨hi, x⟩
    exact ⟨(14, 13), by simp [forms], by simpa using sq_dvd_of_not_dvd hp h' hR⟩
  · -- p ∣ 15 * t + 14
    have h' : p ^ 2 ∣ (15 * t + 14) * ((6 * t + 5) * ((35 * t + 36) * ((t + 1) * ((210 * t + 181) * ((14 * t + 13)))))) := by
      have e : (6 * t + 5) * (35 * t + 36) * ((t + 1) * (210 * t + 181)) * ((14 * t + 13) * (15 * t + 14)) = (15 * t + 14) * ((6 * t + 5) * ((35 * t + 36) * ((t + 1) * ((210 * t + 181) * ((14 * t + 13)))))) := by ring
      rwa [e] at h
    have hR : ¬ p ∣ (6 * t + 5) * ((35 * t + 36) * ((t + 1) * ((210 * t + 181) * ((14 * t + 13))))) := by
      simp only [hp.dvd_mul, not_or]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x; exact n16 ⟨x, hi⟩
      · intro x; exact n26 ⟨x, hi⟩
      · intro x; exact n36 ⟨x, hi⟩
      · intro x; exact n46 ⟨x, hi⟩
      · intro x; exact n56 ⟨x, hi⟩
    exact ⟨(15, 14), by simp [forms], by simpa using sq_dvd_of_not_dvd hp h' hR⟩

end Erdos727.K3

end
