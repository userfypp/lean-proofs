module

public import proofs.erdos727.family
public import proofs.erdos727.rho
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Erdős #727, k = 2: de la densidad a la infinitud

La nota candidata afirma (su ecuación (1)) que, para `T` grande, al menos `(ρ − ε)·T` de
los `t ∈ [T, 2T]` hacen bueno a `n = F t`. Esa afirmación es `DensityClaim` y no está
demostrada. Aquí se demuestra, sin `sorry`, que implica el enunciado del problema.
-/

@[expose] public section

namespace Proofs.Erdos727

open Filter Finset

instance : DecidablePred Good := fun _ => inferInstanceAs (Decidable (_ ∣ _))

/-- La afirmación central de la nota candidata. Abierta. -/
def DensityClaim : Prop :=
  ∀ ε > 0, ∀ᶠ T in atTop,
    (rho - ε) * T ≤ (((Icc T (2 * T)).filter fun t => Good (F t)).card : ℝ)

theorem F_strictMono : StrictMono F := by
  intro a b hab
  unfold F
  have : a ^ 2 < b ^ 2 := Nat.pow_lt_pow_left hab (by norm_num)
  omega

/-- Infinitos `t` buenos dan infinitos `n` buenos. -/
theorem statement_of_family (h : {t | Good (F t)}.Infinite) : Statement := by
  exact (h.image F_strictMono.injective.injOn).mono (by
    rintro _ ⟨t, ht, rfl⟩
    exact ht)

theorem statement_of_densityClaim (h : DensityClaim) : Statement := by
  have hr := rho_pos
  have h1 := h (rho / 2) (by positivity)
  refine statement_of_family ?_
  rw [← Nat.frequently_atTop_iff_infinite]
  rw [Filter.frequently_atTop]
  intro a
  obtain ⟨T, hT⟩ := (h1.and (eventually_ge_atTop (max a 1))).exists_forall_of_atTop
  obtain ⟨hT1, hT2⟩ := hT (max a 1 + T) (by omega)
  set S := max a 1 + T with hS
  have hSpos : (1 : ℝ) ≤ S := by exact_mod_cast (by omega : 1 ≤ S)
  have hpos : (0 : ℝ) < ((((Icc S (2 * S)).filter fun t => Good (F t)).card : ℕ) : ℝ) := by
    refine lt_of_lt_of_le ?_ hT1
    have : 0 < (rho - rho / 2) * (S : ℝ) := by
      apply mul_pos <;> linarith
    exact this
  have hne : ((Icc S (2 * S)).filter fun t => Good (F t)).Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast hpos
  obtain ⟨t, ht⟩ := hne
  rw [Finset.mem_filter, Finset.mem_Icc] at ht
  exact ⟨t, by omega, ht.2⟩

end Proofs.Erdos727

end
