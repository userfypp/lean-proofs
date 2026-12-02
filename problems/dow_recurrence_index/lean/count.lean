module

public import problems.dow_recurrence_index.lean.skeleton
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Image

/-!
# Counting length vectors

For a list of chain types, `Comp tl n` is the set of admissible length vectors with sum `n`:
length `1` for a single chord and at least `2` for a parallel or nested chain. With `s` single
chords and `j ≥ 1` other chains there are `C(n - s - j - 1, j - 1)` of them (stars and bars),
`cf j s n` below.
-/

@[expose] public section

namespace DOW

/-- An admissible length for a chain of type `ty`. -/
def okLen (ty : Ty) (a : ℕ) : Prop := if ty = .one then a = 1 else 2 ≤ a

instance (ty : Ty) (a : ℕ) : Decidable (okLen ty a) := by unfold okLen; infer_instance

/-- The admissible length vectors for the types `tl`, with sum `n`. -/
def Comp : List Ty → ℕ → Finset (List ℕ)
  | [], n => if n = 0 then {[]} else ∅
  | ty :: tl, n =>
    if ty = .one then (if 1 ≤ n then (Comp tl (n - 1)).image (List.cons 1) else ∅)
    else (Finset.range (n - 1)).biUnion (fun b => (Comp tl b).image (List.cons (n - b)))

theorem mem_Comp : ∀ (tl : List Ty) (n : ℕ) (l : List ℕ),
    l ∈ Comp tl n ↔ List.Forall₂ okLen tl l ∧ l.sum = n
  | [], n, l => by
    unfold Comp
    split_ifs with h
    · subst h; cases l <;> simp
    · constructor
      · simp
      · rintro ⟨h1, h2⟩
        rw [List.forall₂_nil_left_iff] at h1
        subst h1; simp at h2; omega
  | ty :: tl, n, l => by
    unfold Comp
    by_cases hty : ty = .one
    · simp only [hty, ite_true]
      split_ifs with hn
      · simp only [Finset.mem_image, mem_Comp tl]
        constructor
        · rintro ⟨l', ⟨h1, h2⟩, rfl⟩
          exact ⟨List.Forall₂.cons (by simp [okLen]) h1, by simp; omega⟩
        · rintro ⟨h1, h2⟩
          cases h1 with
          | cons ha h1 =>
            rename_i a l'
            simp only [okLen, ite_true] at ha
            subst ha
            exact ⟨l', ⟨h1, by simp at h2; omega⟩, rfl⟩
      · simp only [Finset.notMem_empty, false_iff, not_and]
        intro h1 h2
        cases h1 with
        | cons ha h1 =>
          simp only [okLen, ite_true] at ha
          subst ha; simp at h2; omega
    · simp only [hty, ite_false, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
        mem_Comp tl]
      constructor
      · rintro ⟨b, hb, l', ⟨h1, h2⟩, rfl⟩
        exact ⟨List.Forall₂.cons (by simp [okLen, hty]; omega) h1, by simp; omega⟩
      · rintro ⟨h1, h2⟩
        cases h1 with
        | cons ha h1 =>
          rename_i a l'
          simp only [okLen, hty, ite_false] at ha
          simp only [List.sum_cons] at h2
          exact ⟨l'.sum, by omega, l', ⟨h1, rfl⟩, by congr 1; omega⟩

/-- The number of admissible length vectors: `j` chains of length `≥ 2`, `s` single chords. -/
def cf (j s n : ℕ) : ℕ :=
  if j = 0 then (if n = s then 1 else 0)
  else if s + j < n then (n - s - j - 1).choose (j - 1) else 0

theorem cf_step (j s n : ℕ) : cf (j + 1) s (n + 2) = cf (j + 1) s (n + 1) + cf j s n := by
  unfold cf
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, zero_add, Nat.sub_self,
      Nat.choose_zero_right, ite_true]
    split_ifs <;> omega
  · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
    by_cases h1 : s + (j + 1) < n
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left h1,
        show n + 2 - s - (j + 1 + 1) - 1 = (n - s - (j + 1) - 1) + 1 by omega,
        show n + 1 - s - (j + 1 + 1) - 1 = n - s - (j + 1) - 1 by omega,
        show j + 1 = j + 1 from rfl, Nat.choose_succ_succ', add_comm]
    · by_cases h2 : s + (j + 1) = n
      · subst h2
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          show s + (j + 1) + 2 - s - (j + 1 + 1) - 1 = 0 by omega,
          Nat.choose_eq_zero_of_lt (by omega)]
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem sum_cf (j s : ℕ) : ∀ n, ∑ b ∈ Finset.range n, cf j s b = cf (j + 1) s (n + 1)
  | 0 => by simp [cf]
  | n + 1 => by rw [Finset.sum_range_succ, sum_cf j s n, cf_step]

theorem card_Comp : ∀ (tl : List Ty) (n : ℕ),
    (Comp tl n).card = cf (tl.length - tl.count .one) (tl.count .one) n
  | [], n => by unfold Comp cf; split_ifs <;> simp_all
  | ty :: tl, n => by
    unfold Comp
    have ih := card_Comp tl
    by_cases hty : ty = .one
    · subst hty
      simp only [ite_true, List.length_cons, List.count_cons_self,
        show tl.length + 1 - (tl.count .one + 1) = tl.length - tl.count .one by omega]
      split_ifs with hn
      · rw [Finset.card_image_of_injective _ (List.cons_injective), ih]
        unfold cf
        split_ifs <;> first | rfl | omega | (congr 1; omega)
      · simp only [Finset.card_empty]
        unfold cf; split_ifs <;> omega
    · simp only [hty, ite_false]
      have hc : (ty :: tl).count .one = tl.count .one := by
        rw [List.count_cons]; simp [hty]
      have hl : (ty :: tl).length - (ty :: tl).count .one =
          tl.length - tl.count .one + 1 := by
        rw [hc]; simp; have := List.count_le_length (a := Ty.one) (l := tl); omega
      rw [hl, hc, Finset.card_biUnion]
      · simp only [Finset.card_image_of_injective _ (List.cons_injective), ih]
        rcases n with _ | n
        · simp [cf]
        · rw [show n + 1 - 1 = n by omega, sum_cf]
      · intro a _ b _ hab
        simp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro l hla hlb
        simp only [Finset.mem_image] at hla hlb
        obtain ⟨l₁, h₁, rfl⟩ := hla
        obtain ⟨l₂, h₂, e⟩ := hlb
        simp only [List.cons.injEq] at e
        have s1 := ((mem_Comp _ _ _).1 h₁).2
        have s2 := ((mem_Comp _ _ _).1 h₂).2
        rw [e.2] at s2
        exact hab (by rw [← s1, ← s2])

end DOW
