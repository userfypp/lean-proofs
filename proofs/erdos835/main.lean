module

public import proofs.erdos835.coloring

/-!
# Erdős #835: resultado parcial

Si se cumple `Property k`, existe un sistema de Steiner `S(t, t+1, k+1+t)` para todo
`t + 1 ≤ k`. En particular, si no existe `S(4, 5, 15)` (resp. `S(4, 5, 17)`), la
`Property 10` (resp. `Property 12`) es falsa. Esas inexistencias son resultados
computacionales clásicos y se mantienen como hipótesis explícitas, nunca como axiomas.
-/

@[expose] public section

namespace Proofs.Erdos835

/-- De `S(k-1, k, 2k)` se deriva `k-1-t` veces hasta `S(t, t+1, k+1+t)`. -/
theorem steiner_of_property {k : ℕ} (h : Property k) (t : ℕ) (ht : t + 1 ≤ k) :
    SteinerExists t (t + 1) (k + 1 + t) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
  have h1 := steiner_of_property_aux (by omega) h
  refine steinerExists_iterate j ?_
  have e1 : t + 1 + j - 1 = t + j := by omega
  have e2 : 2 * (t + 1 + j) = t + 1 + j + 1 + t + j := by omega
  rw [e1, e2] at h1
  exact h1

theorem not_property_10 (h : ¬ SteinerExists 4 5 15) : ¬ Property 10 :=
  fun hp => h (steiner_of_property hp 4 (by omega))

theorem not_property_12 (h : ¬ SteinerExists 4 5 17) : ¬ Property 12 :=
  fun hp => h (steiner_of_property hp 4 (by omega))

end Proofs.Erdos835
