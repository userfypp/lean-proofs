module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Set.Function

/-!
# Adjacent entries of a list

`Adj L x y`: the entry `x` is immediately followed by `y` somewhere in `L`.
-/

@[expose] public section

namespace DOW

variable {β γ : Type*}

/-- `x` is immediately followed by `y` somewhere in `L`. -/
def Adj (L : List β) (x y : β) : Prop := ∃ l₁ l₂, L = l₁ ++ x :: y :: l₂

@[simp] theorem adj_nil (x y : β) : ¬ Adj [] x y := by
  rintro ⟨l₁, l₂, h⟩; simp at h

theorem adj_cons {a : β} {l : List β} {x y : β} :
    Adj (a :: l) x y ↔ (a = x ∧ l.head? = some y) ∨ Adj l x y := by
  constructor
  · rintro ⟨l₁, l₂, h⟩
    cases l₁ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      left; exact ⟨h.1, by simp [h.2]⟩
    | cons b l₁ =>
      simp only [List.cons_append, List.cons.injEq] at h
      right; exact ⟨l₁, l₂, h.2⟩
  · rintro (⟨rfl, h⟩ | ⟨l₁, l₂, rfl⟩)
    · cases l with
      | nil => simp at h
      | cons b l =>
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h; exact ⟨[], l, rfl⟩
    · exact ⟨a :: l₁, l₂, rfl⟩

@[simp] theorem adj_singleton (a x y : β) : ¬ Adj [a] x y := by
  rw [adj_cons]; simp

theorem adj_pair (x y : β) : Adj [x, y] x y := ⟨[], [], rfl⟩

theorem adj_append {l₁ l₂ : List β} {x y : β} :
    Adj (l₁ ++ l₂) x y ↔
      Adj l₁ x y ∨ Adj l₂ x y ∨ (l₁.getLast? = some x ∧ l₂.head? = some y) := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    rw [List.cons_append, adj_cons, ih, adj_cons]
    cases l with
    | nil => simp; tauto
    | cons b l =>
      simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]
      tauto

theorem Adj.mem_left {L : List β} {x y : β} (h : Adj L x y) : x ∈ L := by
  obtain ⟨l₁, l₂, rfl⟩ := h; simp

theorem Adj.mem_right {L : List β} {x y : β} (h : Adj L x y) : y ∈ L := by
  obtain ⟨l₁, l₂, rfl⟩ := h; simp

theorem Adj.map (f : β → γ) {L : List β} {x y : β} (h : Adj L x y) :
    Adj (L.map f) (f x) (f y) := by
  obtain ⟨l₁, l₂, rfl⟩ := h; exact ⟨l₁.map f, l₂.map f, by simp⟩

theorem adj_of_map {f : β → γ} {L : List β} {u v : γ} (h : Adj (L.map f) u v) :
    ∃ x y, Adj L x y ∧ f x = u ∧ f y = v := by
  obtain ⟨l₁, l₂, h⟩ := h
  obtain ⟨l₁', r, rfl, rfl, hr⟩ := List.map_eq_append_iff.1 h
  obtain ⟨x, r', rfl, rfl, hr'⟩ := List.map_eq_cons_iff.1 hr
  obtain ⟨y, l₂', rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hr'
  exact ⟨x, y, ⟨l₁', l₂', rfl⟩, rfl, rfl⟩

theorem adj_map_iff {f : β → γ} {L : List β} (hf : Set.InjOn f {x | x ∈ L}) {x y : β}
    (hx : x ∈ L) (hy : y ∈ L) : Adj (L.map f) (f x) (f y) ↔ Adj L x y := by
  refine ⟨fun h => ?_, Adj.map f⟩
  obtain ⟨x', y', h', hx', hy'⟩ := adj_of_map h
  rw [hf h'.mem_left hx hx', hf h'.mem_right hy hy'] at h'
  exact h'

theorem adj_reverse {L : List β} {x y : β} : Adj L.reverse x y ↔ Adj L y x := by
  constructor
  · rintro ⟨l₁, l₂, h⟩
    refine ⟨l₂.reverse, l₁.reverse, ?_⟩
    rw [← List.reverse_reverse L, h]; simp
  · rintro ⟨l₁, l₂, rfl⟩
    exact ⟨l₂.reverse, l₁.reverse, by simp⟩

theorem Adj.ne {L : List β} (hL : L.Nodup) {x y : β} (h : Adj L x y) : x ≠ y := by
  obtain ⟨l₁, l₂, rfl⟩ := h
  intro hxy; subst hxy
  simp [List.nodup_append, List.nodup_cons] at hL

theorem Adj.unique_right {L : List β} (hL : L.Nodup) {x y y' : β} (h : Adj L x y)
    (h' : Adj L x y') : y = y' := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rw [adj_cons] at h h'
    rw [List.nodup_cons] at hL
    rcases h with ⟨rfl, h⟩ | h <;> rcases h' with ⟨e, h'⟩ | h'
    · rw [h] at h'; exact Option.some_injective _ h'
    · exact absurd h'.mem_left hL.1
    · subst e; exact absurd h.mem_left hL.1
    · exact ih hL.2 h h'

theorem Adj.unique_left {L : List β} (hL : L.Nodup) {x x' y : β} (h : Adj L x y)
    (h' : Adj L x' y) : x = x' := by
  rw [← adj_reverse] at h h'
  exact Adj.unique_right (List.nodup_reverse.2 hL) h h'

theorem Adj.not_symm {L : List β} (hL : L.Nodup) {x y : β} (h : Adj L x y) : ¬ Adj L y x := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    intro h'
    rw [adj_cons] at h h'
    rw [List.nodup_cons] at hL
    rcases h with ⟨rfl, h⟩ | h <;> rcases h' with ⟨e, h'⟩ | h'
    · subst e; exact hL.1 (List.mem_of_mem_head? h)
    · exact hL.1 h'.mem_right
    · subst e; exact hL.1 h.mem_right
    · exact ih hL.2 h h'

/-- Adjacent entries of `(List.range n).map g`. -/
theorem adj_range_map {n : ℕ} {g : ℕ → β} {x y : β} :
    Adj ((List.range n).map g) x y ↔ ∃ j, j + 1 < n ∧ g j = x ∧ g (j + 1) = y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, adj_append, ih]
    simp only [List.map_cons, List.map_nil, adj_singleton, false_or, List.getLast?_map,
      List.getLast?_range, List.head?_cons]
    constructor
    · rintro (⟨j, hj, rfl, rfl⟩ | ⟨h1, h2⟩)
      · exact ⟨j, by omega, rfl, rfl⟩
      · split_ifs at h1 with hn
        · simp at h1
        · simp only [Option.map_some, Option.some.injEq] at h1 h2
          exact ⟨n - 1, by omega, h1, by rw [show n - 1 + 1 = n by omega]; exact h2⟩
    · rintro ⟨j, hj, rfl, rfl⟩
      by_cases hjn : j + 1 < n
      · exact Or.inl ⟨j, hjn, rfl, rfl⟩
      · right
        obtain rfl : j + 1 = n := by omega
        simp

/-- Adjacent entries of a concatenation of nonempty blocks: inside a block, or the last entry
of a block followed by the first entry of the next. -/
theorem adj_flatten {B : List (List β)} (hB : ∀ b ∈ B, b ≠ []) {x y : β} :
    Adj B.flatten x y ↔ (∃ b ∈ B, Adj b x y) ∨
      ∃ k, ∃ h : k + 1 < B.length, B[k].getLast? = some x ∧ B[k + 1].head? = some y := by
  induction B with
  | nil => simp
  | cons b B ih =>
    have ih := ih (fun c hc => hB c (by simp [hc]))
    rw [List.flatten_cons, adj_append, ih]
    have hb : b ≠ [] := hB b (by simp)
    constructor
    · rintro (h | (⟨c, hc, h⟩ | ⟨k, hk, h1, h2⟩) | ⟨h1, h2⟩)
      · exact Or.inl ⟨b, by simp, h⟩
      · exact Or.inl ⟨c, by simp [hc], h⟩
      · exact Or.inr ⟨k + 1, by simp; omega, by simpa using h1, by simpa using h2⟩
      · cases B with
        | nil => simp at h2
        | cons c B =>
          have hc : c ≠ [] := hB c (by simp)
          refine Or.inr ⟨0, by simp, by simpa using h1, ?_⟩
          simp only [List.flatten_cons] at h2
          cases c with
          | nil => exact absurd rfl hc
          | cons a c => simpa using h2
    · rintro (⟨c, hc, h⟩ | ⟨k, hk, h1, h2⟩)
      · rcases List.mem_cons.1 hc with rfl | hc
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inl ⟨c, hc, h⟩))
      · cases k with
        | zero =>
          right; right
          cases B with
          | nil => simp at hk
          | cons c B =>
            refine ⟨by simpa using h1, ?_⟩
            have hc : c ≠ [] := hB c (by simp)
            cases c with
            | nil => exact absurd rfl hc
            | cons a c => simpa using h2
        | succ k =>
          exact Or.inr (Or.inl (Or.inr ⟨k, by simp at hk; omega, by simpa using h1,
            by simpa using h2⟩))

end DOW
