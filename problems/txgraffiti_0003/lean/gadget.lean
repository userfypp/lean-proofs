module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# The gadget

A 3-CNF `U` on seven internal variables and one outer literal `a`, with ten clauses. Every
internal literal occurs exactly twice and `a` occurs twice. Write `cost` for the number of
assigned internal variables plus the number of clauses with no true literal, over *partial*
assignments in which every unassigned variable has both of its literals in such clauses.
The finite check `gadget_bound` says:

* if `a` is true, `cost ≥ 7`;
* if `a` is not true, `cost ≥ 8`.

The second bound contains the unsatisfiability of `U` with `a` false (a full assignment
costs `7` plus the number of falsified clauses).
-/

@[expose] public section

namespace Txgraffiti3

/-- A literal of the gadget: `none` is the outer literal, `some (k, b)` is internal variable `k`,
positive if `b`. -/
abbrev GLit := Option (Fin 7 × Bool)

/-- The ten clauses. -/
def gadget : Fin 10 → Fin 3 → GLit :=
  ![![some (1, true), some (0, false), none],
    ![some (1, true), some (5, false), some (4, false)],
    ![some (6, false), some (3, false), some (4, true)],
    ![some (0, false), some (6, true), some (1, false)],
    ![some (6, false), some (5, true), some (2, true)],
    ![some (6, true), some (2, true), some (0, true)],
    ![some (1, false), none, some (4, false)],
    ![some (3, true), some (4, true), some (5, false)],
    ![some (2, false), some (3, false), some (0, true)],
    ![some (5, true), some (3, true), some (2, false)]]

/-- Truth value of a gadget literal, given the value `o` of the outer literal and a partial
assignment `τ` of the internal variables. -/
def litTrue (o : Bool) (τ : Fin 7 → Option Bool) : GLit → Bool
  | none => o
  | some (k, b) => decide (τ k = some b)

/-- Clause `j` has no true literal. -/
def UnsatG (o : Bool) (τ : Fin 7 → Option Bool) (j : Fin 10) : Prop :=
  ∀ p, litTrue o τ (gadget j p) = false

instance (o : Bool) (τ : Fin 7 → Option Bool) (j : Fin 10) : Decidable (UnsatG o τ j) := by
  unfold UnsatG; infer_instance

/-- Every unassigned internal variable has each of its two literals in a clause with no
true literal. -/
def ValidG (o : Bool) (τ : Fin 7 → Option Bool) : Prop :=
  ∀ k, τ k = none → ∀ b, ∃ j, UnsatG o τ j ∧ ∃ p, gadget j p = some (k, b)

instance (o : Bool) (τ : Fin 7 → Option Bool) : Decidable (ValidG o τ) := by
  unfold ValidG; infer_instance

/-- Assigned internal variables plus clauses with no true literal. -/
def costG (o : Bool) (τ : Fin 7 → Option Bool) : ℕ :=
  (Finset.univ.filter fun k => τ k ≠ none).card + (Finset.univ.filter fun j => UnsatG o τ j).card

theorem gadget_bound_vec : ∀ o : Bool, ∀ a₀ a₁ a₂ a₃ a₄ a₅ a₆ : Option Bool,
    ValidG o ![a₀, a₁, a₂, a₃, a₄, a₅, a₆] →
      (if o then 7 else 8) ≤ costG o ![a₀, a₁, a₂, a₃, a₄, a₅, a₆] := by
  decide +kernel

theorem gadget_bound (o : Bool) (τ : Fin 7 → Option Bool) (h : ValidG o τ) :
    (if o then 7 else 8) ≤ costG o τ := by
  have e : τ = ![τ 0, τ 1, τ 2, τ 3, τ 4, τ 5, τ 6] := by
    funext k; fin_cases k <;> rfl
  rw [e] at h ⊢
  exact gadget_bound_vec o _ _ _ _ _ _ _ h

end Txgraffiti3

end
