module

public import problems.txgraffiti_0003.lean.gadget
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

/-!
# The formula

Two copies of the gadget, the first with outer literal `x`, the second with outer literal
`¬x`. Variables are `Var = Option (Bool × Fin 7)`: `none` is `x`, `some (β, k)` is internal
variable `k` of copy `β`. Clauses are `Cl = Bool × Fin 10`. Every literal occurs in exactly two
clauses and every clause has three literals on distinct variables.

`cost_bound`: for a partial assignment in which every unassigned variable has both literals in
clauses without a true literal, the number of assigned variables plus the number of such
clauses is at least `16`.
-/

@[expose] public section

namespace Txgraffiti3

abbrev Var := Option (Bool × Fin 7)
abbrev Cl := Bool × Fin 10

/-- The literal in position `p` of clause `w`, as a variable and a sign. -/
def clLit : Cl → Fin 3 → Var × Bool
  | (β, j), p =>
    match gadget j p with
    | none => (none, !β)
    | some (k, b) => (some (β, k), b)

/-- The literal `(v, b)` occurs in clause `w`. -/
def Occ (w : Cl) (v : Var) (b : Bool) : Prop := ∃ p, clLit w p = (v, b)

instance (w : Cl) (v : Var) (b : Bool) : Decidable (Occ w v b) := by
  unfold Occ; infer_instance

theorem occ_card (v : Var) (b : Bool) : (Finset.univ.filter fun w => Occ w v b).card = 2 := by
  revert v b; decide +kernel

theorem lit_card (w : Cl) :
    (Finset.univ.filter fun vb : Var × Bool => Occ w vb.1 vb.2).card = 3 := by
  revert w; decide +kernel

/-- Clause `w` has no true literal under the partial assignment `σ`. -/
def Unsat (σ : Var → Option Bool) (w : Cl) : Prop :=
  ∀ p, σ (clLit w p).1 ≠ some (clLit w p).2

instance (σ : Var → Option Bool) (w : Cl) : Decidable (Unsat σ w) := by
  unfold Unsat; infer_instance

/-- Every unassigned variable has both of its literals in clauses with no true literal. -/
def Valid (σ : Var → Option Bool) : Prop :=
  ∀ v, σ v = none → ∀ b, ∃ w, Unsat σ w ∧ Occ w v b

/-- Assigned variables plus clauses with no true literal. -/
def cost (σ : Var → Option Bool) : ℕ :=
  (Finset.univ.filter fun v => σ v ≠ none).card + (Finset.univ.filter fun w => Unsat σ w).card

/-- The restriction of `σ` to copy `β`. -/
def restr (σ : Var → Option Bool) (β : Bool) : Fin 7 → Option Bool := fun k => σ (some (β, k))

/-- The outer literal of copy `β` is `x` if `β = false` and `¬x` if `β = true`. -/
def outer (σ : Var → Option Bool) (β : Bool) : Bool := decide (σ none = some (!β))

theorem unsat_iff (σ : Var → Option Bool) (β : Bool) (j : Fin 10) :
    Unsat σ (β, j) ↔ UnsatG (outer σ β) (restr σ β) j := by
  unfold Unsat UnsatG
  refine forall_congr' fun p => ?_
  unfold clLit litTrue outer restr
  rcases h : gadget j p with _ | ⟨k, b⟩ <;> simp [h]

theorem occ_some_iff (β : Bool) (k : Fin 7) (b : Bool) (w : Cl) :
    Occ w (some (β, k)) b ↔ w.1 = β ∧ ∃ p, gadget w.2 p = some (k, b) := by
  obtain ⟨β', j⟩ := w
  unfold Occ clLit
  constructor
  · rintro ⟨p, hp⟩
    revert hp
    rcases h : gadget j p with _ | ⟨k', b'⟩
    · simp [h]
    · intro hp
      simp only [h, Prod.mk.injEq, Option.some.injEq] at hp
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hp
      exact ⟨rfl, p, h⟩
  · rintro ⟨rfl, p, hp⟩
    exact ⟨p, by simp [hp]⟩

theorem validG_of_valid (σ : Var → Option Bool) (h : Valid σ) (β : Bool) :
    ValidG (outer σ β) (restr σ β) := by
  intro k hk b
  obtain ⟨⟨β', j⟩, hu, ho⟩ := h (some (β, k)) hk b
  obtain ⟨rfl, p, hp⟩ := (occ_some_iff β k b _).1 ho
  exact ⟨j, (unsat_iff σ β' j).1 hu, p, hp⟩

theorem card_filter_ite {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = ∑ a, if P a then 1 else 0 := by
  rw [Finset.card_filter]

theorem cost_split (σ : Var → Option Bool) :
    cost σ = (if σ none ≠ none then 1 else 0) +
      costG (outer σ false) (restr σ false) + costG (outer σ true) (restr σ true) := by
  unfold cost costG
  simp only [card_filter_ite, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool,
    unsat_iff]
  unfold restr
  omega

theorem cost_bound (σ : Var → Option Bool) (h : Valid σ) : 16 ≤ cost σ := by
  rw [cost_split]
  have h0 := gadget_bound _ _ (validG_of_valid σ h false)
  have h1 := gadget_bound _ _ (validG_of_valid σ h true)
  rcases hx : σ none with _ | _ | _ <;>
    simp only [outer, hx, reduceCtorEq, decide_false, decide_true, Bool.not_false, Bool.not_true,
      Option.some.injEq, Bool.false_eq_true, Bool.true_eq_false,
      ne_eq, not_true_eq_false, not_false_eq_true, ite_true, ite_false] at h0 h1 ⊢ <;> omega

end Txgraffiti3

end
