module

public import problems.txgraffiti_0003.lean.formula
public import problems.txgraffiti_0003.lean.defs
public import Mathlib.Data.Fintype.Sum

/-!
# The graphs `G t`

`G t` is the formula-incidence graph of the formula, with every vertex replaced by `t`
pairwise non-adjacent twins. Vertex `inl ((v, b), i)` is copy `i` of the literal `(v, b)`;
vertex `inr (w, i)` is copy `i` of clause `w`. The two literals of a variable are completely
joined, and a clause is completely joined to its three literals. `G 1` is a cubic graph on
50 vertices, and `G t` is `3t`-regular on `50t` vertices.
-/

@[expose] public section

namespace Txgraffiti3

open Finset

abbrev Vtx (t : ℕ) := ((Var × Bool) × Fin t) ⊕ (Cl × Fin t)

instance (t : ℕ) : DecidableEq (Vtx t) := inferInstance

def adjRel (t : ℕ) : Vtx t → Vtx t → Prop
  | .inl ((x, b), _), .inl ((y, c), _) => x = y ∧ b ≠ c
  | .inl ((x, b), _), .inr (w, _) => Occ w x b
  | .inr (w, _), .inl ((x, b), _) => Occ w x b
  | .inr _, .inr _ => False

def G (t : ℕ) : SimpleGraph (Vtx t) where
  Adj := adjRel t
  symm := ⟨by
    rintro (⟨⟨x, b⟩, i⟩ | ⟨w, i⟩) (⟨⟨y, c⟩, j⟩ | ⟨w', j⟩) h <;> simp only [adjRel] at h ⊢
    · exact ⟨h.1.symm, Ne.symm h.2⟩
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (⟨⟨x, b⟩, i⟩ | ⟨w, i⟩) h <;> simp [adjRel] at h⟩

instance (t : ℕ) : DecidableRel (G t).Adj := fun u v =>
  match u, v with
  | .inl ((x, b), _), .inl ((y, c), _) => inferInstanceAs (Decidable (x = y ∧ b ≠ c))
  | .inl ((x, b), _), .inr (w, _) => inferInstanceAs (Decidable (Occ w x b))
  | .inr (w, _), .inl ((x, b), _) => inferInstanceAs (Decidable (Occ w x b))
  | .inr _, .inr _ => isFalse id

@[simp] theorem adj_ll {t : ℕ} (x y : Var) (b c : Bool) (i j : Fin t) :
    (G t).Adj (.inl ((x, b), i)) (.inl ((y, c), j)) ↔ x = y ∧ b ≠ c := Iff.rfl
@[simp] theorem adj_lr {t : ℕ} (x : Var) (b : Bool) (i : Fin t) (w : Cl) (j : Fin t) :
    (G t).Adj (.inl ((x, b), i)) (.inr (w, j)) ↔ Occ w x b := Iff.rfl
@[simp] theorem adj_rl {t : ℕ} (x : Var) (b : Bool) (i : Fin t) (w : Cl) (j : Fin t) :
    (G t).Adj (.inr (w, j)) (.inl ((x, b), i)) ↔ Occ w x b := Iff.rfl
@[simp] theorem adj_rr {t : ℕ} (w w' : Cl) (i j : Fin t) :
    ¬ (G t).Adj (.inr (w, i)) (.inr (w', j)) := id

/-! ### Regularity -/

theorem sum_copies {α : Type*} [Fintype α] (t : ℕ) (P : α → Prop) [DecidablePred P] :
    (∑ a : α × Fin t, if P a.1 then 1 else 0) = t * (univ.filter P).card := by
  rw [Fintype.sum_prod_type, card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> simp

theorem lit_nbr_card (x : Var) (b : Bool) :
    (univ.filter fun vb : Var × Bool => x = vb.1 ∧ b ≠ vb.2).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨(x, !b), ?_⟩
  ext ⟨y, c⟩
  simp only [mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, h⟩; cases b <;> cases c <;> simp_all
  · rintro ⟨rfl, rfl⟩; cases b <;> simp

theorem degree_eq (t : ℕ) (u : Vtx t) : (G t).degree u = 3 * t := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_filter, Fintype.sum_sum_type]
  rcases u with ⟨⟨x, b⟩, i⟩ | ⟨w, i⟩
  · have h1 := sum_copies t (fun vb : Var × Bool => x = vb.1 ∧ b ≠ vb.2)
    have h2 := sum_copies t (fun w : Cl => Occ w x b)
    rw [lit_nbr_card] at h1
    rw [occ_card] at h2
    change ((∑ a : (Var × Bool) × Fin t, if x = a.1.1 ∧ b ≠ a.1.2 then 1 else 0) +
      ∑ a : Cl × Fin t, if Occ a.1 x b then 1 else 0) = 3 * t
    rw [h1, h2]; omega
  · have h := sum_copies t (fun vb : Var × Bool => Occ w vb.1 vb.2)
    rw [lit_card] at h
    change ((∑ a : (Var × Bool) × Fin t, if Occ w a.1.1 a.1.2 then 1 else 0) +
      ∑ a : Cl × Fin t, if False then 1 else 0) = 3 * t
    rw [h]; simp [mul_comm]

/-! ### A maximal matching with `15 t` edges -/

def matching (t : ℕ) : Finset (Sym2 (Vtx t)) :=
  (univ : Finset (Var × Fin t)).image fun vi => s(.inl ((vi.1, true), vi.2), .inl ((vi.1, false), vi.2))

theorem mem_matching {t : ℕ} {e : Sym2 (Vtx t)} :
    e ∈ matching t ↔ ∃ v i, e = s(.inl ((v, true), i), .inl ((v, false), i)) := by
  simp [matching, eq_comm]

theorem matching_card (t : ℕ) : (matching t).card = 15 * t := by
  rw [matching, card_image_of_injective]
  · simp [Fintype.card_option, Fintype.card_prod]
  · rintro ⟨v, i⟩ ⟨v', i'⟩ h
    simp only [Sym2.eq_iff, Sum.inl.injEq, Prod.mk.injEq, Bool.true_eq_false,
      Bool.false_eq_true, and_false, false_and, or_false] at h
    obtain ⟨⟨rfl, -⟩, rfl⟩ := h.1
    rfl

theorem matching_isEdgeMatching (t : ℕ) : (G t).IsEdgeMatching (matching t) := by
  refine ⟨?_, ?_⟩
  · intro e he
    obtain ⟨v, i, rfl⟩ := mem_matching.1 he
    simp
  · intro e₁ h₁ e₂ h₂
    obtain ⟨v, i, rfl⟩ := mem_matching.1 h₁
    obtain ⟨v', i', rfl⟩ := mem_matching.1 h₂
    by_cases h : v = v' ∧ i = i'
    · obtain ⟨rfl, rfl⟩ := h; exact Or.inl rfl
    · right
      rintro u ⟨hu₁, hu₂⟩
      simp only [Sym2.mem_iff] at hu₁ hu₂
      rcases hu₁ with rfl | rfl <;> rcases hu₂ with h' | h' <;>
        simp only [Sum.inl.injEq, Prod.mk.injEq] at h' <;> exact h ⟨h'.1.1, h'.2⟩

/-- Every edge meets a literal vertex, and every literal vertex is covered by the matching. -/
theorem matching_isMaximal (t : ℕ) : (G t).IsMaximalEdgeMatching (matching t) := by
  refine ⟨matching_isEdgeMatching t, ?_⟩
  intro e he hne hm
  -- an endpoint of `e` that is a literal vertex
  have key : ∃ v b i, Sum.inl ((v, b), i) ∈ e := by
    induction e using Sym2.ind with
    | h a c =>
      rcases a with ⟨⟨v, b⟩, i⟩ | ⟨w, i⟩
      · exact ⟨v, b, i, Sym2.mem_mk_left _ _⟩
      · rcases c with ⟨⟨v, b⟩, j⟩ | ⟨w', j⟩
        · exact ⟨v, b, j, Sym2.mem_mk_right _ _⟩
        · exact absurd he (adj_rr w w' i j)
  obtain ⟨v, b, i, hv⟩ := key
  have hm' : s(.inl ((v, true), i), .inl ((v, false), i)) ∈ matching t := mem_matching.2 ⟨v, i, rfl⟩
  rcases hm.2 e (mem_insert_self _ _) _ (mem_insert_of_mem hm') with h | h
  · exact hne (h ▸ hm')
  · exact h (.inl ((v, b), i)) ⟨hv, by cases b <;> simp⟩

theorem saturationNumber_le (t : ℕ) : (G t).saturationNumber ≤ 15 * t :=
  Nat.sInf_le ⟨matching t, matching_isMaximal t, matching_card t⟩

/-! ### Independent dominating sets have at least `16 t` vertices -/

/-- The vertex set determined by a partial assignment: the copies of the true literals and of
the clauses with no true literal. -/
def InS {t : ℕ} (σ : Var → Option Bool) : Vtx t → Prop
  | .inl ((v, b), _) => σ v = some b
  | .inr (w, _) => Unsat σ w

instance {t : ℕ} (σ : Var → Option Bool) : DecidablePred (InS (t := t) σ) := fun u =>
  match u with
  | .inl ((v, b), _) => inferInstanceAs (Decidable (σ v = some b))
  | .inr (w, _) => inferInstanceAs (Decidable (Unsat σ w))

def S (t : ℕ) (σ : Var → Option Bool) : Finset (Vtx t) := univ.filter (InS σ)

theorem mem_S_inl {t : ℕ} {σ : Var → Option Bool} {v : Var} {b : Bool} {i : Fin t} :
    Sum.inl ((v, b), i) ∈ S t σ ↔ σ v = some b := by simp [S, InS]

theorem mem_S_inr {t : ℕ} {σ : Var → Option Bool} {w : Cl} {i : Fin t} :
    Sum.inr (w, i) ∈ S t σ ↔ Unsat σ w := by simp [S, InS]

theorem assigned_card (σ : Var → Option Bool) :
    (univ.filter fun vb : Var × Bool => σ vb.1 = some vb.2).card =
      (univ.filter fun v => σ v ≠ none).card := by
  rw [card_filter, card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Fintype.sum_bool]
  rcases σ v with _ | _ | _ <;> simp

theorem card_S (t : ℕ) (σ : Var → Option Bool) : (S t σ).card = t * cost σ := by
  have h1 := sum_copies t (fun vb : Var × Bool => σ vb.1 = some vb.2)
  have h2 := sum_copies t (fun w : Cl => Unsat σ w)
  rw [assigned_card] at h1
  rw [S, card_filter, Fintype.sum_sum_type, cost, mul_add]
  change ((∑ a : (Var × Bool) × Fin t, if σ a.1.1 = some a.1.2 then 1 else 0) +
      ∑ a : Cl × Fin t, if Unsat σ a.1 then 1 else 0) = _
  rw [h1, h2]

/-- The set of a valid partial assignment is independent and dominating. -/
theorem S_indep_dom (t : ℕ) (σ : Var → Option Bool) (h : Valid σ) :
    (G t).IsIndepSet (S t σ) ∧ (G t).IsDominating (S t σ) := by
  refine ⟨?_, ?_⟩
  · rintro (⟨⟨x, b⟩, i⟩ | ⟨w, i⟩) hu (⟨⟨y, c⟩, j⟩ | ⟨w', j⟩) hu' - hadj <;>
      simp only [mem_coe, mem_S_inl, mem_S_inr] at hu hu'
    · obtain ⟨rfl, hbc⟩ := hadj
      exact hbc (Option.some.inj (hu.symm.trans hu'))
    · obtain ⟨p, hp⟩ := hadj
      exact hu' p (by rw [hp]; exact hu)
    · obtain ⟨p, hp⟩ := hadj
      exact hu p (by rw [hp]; exact hu')
    · exact adj_rr w w' i j hadj
  · rintro (⟨⟨x, b⟩, i⟩ | ⟨w, i⟩)
    · rcases hx : σ x with _ | c
      · obtain ⟨w, hw, hocc⟩ := h x hx b
        exact Or.inr ⟨.inr (w, i), mem_S_inr.2 hw, hocc⟩
      · by_cases hbc : b = c
        · subst hbc; exact Or.inl (mem_S_inl.2 hx)
        · exact Or.inr ⟨.inl ((x, c), i), mem_S_inl.2 hx, rfl, hbc⟩
    · by_cases hw : Unsat σ w
      · exact Or.inl (mem_S_inr.2 hw)
      · simp only [Unsat, not_forall, not_not] at hw
        obtain ⟨p, hp⟩ := hw
        exact Or.inr ⟨.inl (clLit w p, i), mem_S_inl.2 hp, p, rfl⟩

/-- The partial assignment read off a set of vertices. -/
noncomputable def sigmaOf {t : ℕ} (D : Finset (Vtx t)) : Var → Option Bool := fun v =>
  open Classical in
  if ∃ i, Sum.inl ((v, true), i) ∈ D then some true
  else if ∃ i, Sum.inl ((v, false), i) ∈ D then some false else none

section lower

variable {t : ℕ} {D : Finset (Vtx t)} (hI : (G t).IsIndepSet (D : Set (Vtx t)))
  (hD : (G t).IsDominating (D : Set (Vtx t)))
include hI

theorem not_adj_of_mem {u u' : Vtx t} (hu : u ∈ D) (hu' : u' ∈ D) : ¬ (G t).Adj u u' := by
  intro h
  exact hI (mem_coe.2 hu) (mem_coe.2 hu') ((G t).ne_of_adj h) h

theorem sigmaOf_of_mem {v : Var} {b : Bool} {i : Fin t} (h : Sum.inl ((v, b), i) ∈ D) :
    sigmaOf D v = some b := by
  unfold sigmaOf
  cases b
  · have : ¬ ∃ j, Sum.inl ((v, true), j) ∈ D := by
      rintro ⟨j, hj⟩
      exact not_adj_of_mem hI hj h (by simp)
    have h' : ∃ j, Sum.inl ((v, false), j) ∈ D := ⟨i, h⟩
    simp only [this, h', ↓reduceIte]
  · have h' : ∃ j, Sum.inl ((v, true), j) ∈ D := ⟨i, h⟩
    simp only [h', ↓reduceIte]

include hD

theorem mem_of_sigmaOf {v : Var} {b : Bool} (h : sigmaOf D v = some b) (i : Fin t) :
    Sum.inl ((v, b), i) ∈ D := by
  have : ∃ i₀, Sum.inl ((v, b), i₀) ∈ D := by
    unfold sigmaOf at h
    split_ifs at h with h₁ h₂ <;> simp only [Option.some.injEq] at h
    · exact h ▸ h₁
    · exact h ▸ h₂
  obtain ⟨i₀, h₀⟩ := this
  by_contra hn
  rcases hD (.inl ((v, b), i)) with h' | ⟨u, hu, hadj⟩
  · exact hn h'
  · apply not_adj_of_mem hI h₀ hu
    rcases u with ⟨⟨y, c⟩, j⟩ | ⟨w, j⟩ <;> exact hadj

theorem mem_of_unsat {w : Cl} (h : Unsat (sigmaOf D) w) (i : Fin t) : Sum.inr (w, i) ∈ D := by
  by_contra hn
  rcases hD (.inr (w, i)) with h' | ⟨u, hu, hadj⟩
  · exact hn h'
  · rcases u with ⟨⟨y, c⟩, j⟩ | ⟨w', j⟩
    · obtain ⟨p, hp⟩ := hadj
      exact h p (by rw [hp]; exact sigmaOf_of_mem hI hu)
    · exact adj_rr w w' i j hadj

theorem valid_sigmaOf (ht : 1 ≤ t) : Valid (sigmaOf D) := by
  intro v hv b
  have i : Fin t := ⟨0, ht⟩
  have hn : Sum.inl ((v, b), i) ∉ D := fun h => by
    rw [sigmaOf_of_mem hI h] at hv; exact Option.some_ne_none _ hv
  rcases hD (.inl ((v, b), i)) with h' | ⟨u, hu, hadj⟩
  · exact absurd h' hn
  · rcases u with ⟨⟨y, c⟩, j⟩ | ⟨w, j⟩
    · obtain ⟨rfl, -⟩ := hadj
      rw [sigmaOf_of_mem hI hu] at hv; exact absurd hv (Option.some_ne_none _)
    · refine ⟨w, ?_, hadj⟩
      intro p hp
      have := mem_of_sigmaOf hI hD hp j
      exact not_adj_of_mem hI this hu ⟨p, rfl⟩

theorem S_subset : S t (sigmaOf D) ⊆ D := by
  rintro (⟨⟨v, b⟩, i⟩ | ⟨w, i⟩) h
  · exact mem_of_sigmaOf hI hD (mem_S_inl.1 h) i
  · exact mem_of_unsat hI hD (mem_S_inr.1 h) i

theorem card_ge (ht : 1 ≤ t) : 16 * t ≤ D.card := by
  calc 16 * t ≤ t * cost (sigmaOf D) := by
        rw [mul_comm]; exact Nat.mul_le_mul_left t (cost_bound _ (valid_sigmaOf hI hD ht))
    _ = (S t (sigmaOf D)).card := (card_S t _).symm
    _ ≤ D.card := card_le_card (S_subset hI hD)

end lower

/-- A valid partial assignment, used to show that independent dominating sets exist. -/
def sigma₀ : Var → Option Bool
  | none => none
  | some (false, k) => ![none, none, none, some false, some false, some false, none] k
  | some (true, k) => ![some false, some true, some true, some false, some true, some true,
      some false] k

theorem valid_sigma₀ : Valid sigma₀ := by
  unfold Valid; decide +kernel

theorem indepDominationNumber_ge (t : ℕ) (ht : 1 ≤ t) : 16 * t ≤ (G t).indepDominationNumber := by
  apply le_csInf
  · obtain ⟨hI, hD⟩ := S_indep_dom t sigma₀ valid_sigma₀
    exact ⟨_, S t sigma₀, ⟨hI, hD, rfl⟩⟩
  · rintro n ⟨D, ⟨hI, hD, rfl⟩⟩
    exact card_ge hI hD ht

end Txgraffiti3

end
