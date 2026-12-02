module

public import problems.dow_recurrence_index.lean.defs

/-!
# Basic facts about reductions

* `PI(w) = 1` exactly for the single chains `a a` and `a aᴿ` (Lemma 3.1 of the write-up).
* `PI(w) = 2` iff `w` is nonempty, not a single chain, and some reduction gives a single chain.
* Relabeling the symbols by a map that is injective on them does not change the index.
* Deleting symbols from a single chain leaves a single chain or the empty word.
-/

@[expose] public section

namespace DOW

variable {α β : Type*}

/-- A single chain: `a a` or `a aᴿ` with `a` nonempty. -/
def SC (w : List α) : Prop := ∃ a : List α, a ≠ [] ∧ (w = a ++ a ∨ w = a ++ a.reverse)

theorem reduces_nil_iff {w : List α} : Reduces w [] ↔ SC w := by
  constructor
  · rintro ⟨u, a, v, z, ha, hw, h⟩
    have h' := h.symm
    simp only [List.append_eq_nil_iff] at h'
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h'
    exact ⟨a, ha, by simpa using hw⟩
  · rintro ⟨a, ha, hw⟩
    exact ⟨[], a, [], [], ha, by simpa using hw, rfl⟩

@[simp] theorem reducesIn_zero {w : List α} : ReducesIn 0 w ↔ w = [] := Iff.rfl

theorem reducesIn_succ {t : ℕ} {w : List α} :
    ReducesIn (t + 1) w ↔ ∃ w', Reduces w w' ∧ ReducesIn t w' := Iff.rfl

theorem reducesIn_one {w : List α} : ReducesIn 1 w ↔ SC w := by
  rw [reducesIn_succ]
  constructor
  · rintro ⟨w', h, rfl⟩; exact reduces_nil_iff.1 h
  · intro h; exact ⟨[], reduces_nil_iff.2 h, rfl⟩

theorem SC.ne_nil {w : List α} (h : SC w) : w ≠ [] := by
  obtain ⟨a, ha, rfl | rfl⟩ := h <;> simp [ha]

theorem patternIndex_eq_two {w : List α} :
    patternIndex w = 2 ↔ w ≠ [] ∧ ¬ SC w ∧ ∃ w', Reduces w w' ∧ SC w' := by
  have h2 : ReducesIn 2 w ↔ ∃ w', Reduces w w' ∧ SC w' := by
    rw [reducesIn_succ]; simp only [reducesIn_one]
  unfold patternIndex
  constructor
  · intro h
    have hne : ({t | ReducesIn t w} : Set ℕ).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Nat.sInf_empty] at h
      exact absurd h (by decide)
    have hmem := Nat.sInf_mem hne
    rw [h] at hmem
    refine ⟨?_, ?_, h2.1 hmem⟩
    · intro h0
      have : sInf {t | ReducesIn t w} ≤ 0 := Nat.sInf_le (show ReducesIn 0 w from h0)
      omega
    · intro h1
      have : sInf {t | ReducesIn t w} ≤ 1 := Nat.sInf_le (show ReducesIn 1 w from reducesIn_one.2 h1)
      omega
  · rintro ⟨h0, h1, h⟩
    have hmem : (2 : ℕ) ∈ {t | ReducesIn t w} := h2.2 h
    have hle := Nat.sInf_le hmem
    have hin := Nat.sInf_mem ⟨2, hmem⟩
    have : sInf {t | ReducesIn t w} ≠ 0 := fun e => h0 (by rw [e] at hin; exact hin)
    have : sInf {t | ReducesIn t w} ≠ 1 := fun e => h1 (by rw [e] at hin; exact reducesIn_one.1 hin)
    omega

/-! ### Relabeling -/

theorem map_injOn_eq {f : α → β} {l₁ l₂ : List α}
    (hf : Set.InjOn f {x | x ∈ l₁ ∨ x ∈ l₂}) (h : l₁.map f = l₂.map f) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a l ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l' =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hab : a = b := hf (by simp) (by simp) h.1
      subst hab
      congr 1
      exact ih (fun x hx y hy hxy => hf (by rcases hx with hx | hx <;> simp [hx])
        (by rcases hy with hy | hy <;> simp [hy]) hxy) h.2

theorem map_eq_append5 {f : α → β} {w : List α} {u a v b z : List β}
    (h : w.map f = u ++ a ++ v ++ b ++ z) :
    ∃ u' a' v' b' z', w = u' ++ a' ++ v' ++ b' ++ z' ∧ u'.map f = u ∧ a'.map f = a ∧
      v'.map f = v ∧ b'.map f = b ∧ z'.map f = z := by
  simp only [List.append_assoc] at h
  obtain ⟨u', r1, rfl, hu, h1⟩ := List.map_eq_append_iff.1 h
  obtain ⟨a', r2, rfl, ha, h2⟩ := List.map_eq_append_iff.1 h1
  obtain ⟨v', r3, rfl, hv, h3⟩ := List.map_eq_append_iff.1 h2
  obtain ⟨b', z', rfl, hb, hz⟩ := List.map_eq_append_iff.1 h3
  exact ⟨u', a', v', b', z', by simp, hu, ha, hv, hb, hz⟩

theorem reduces_map {f : α → β} {w w' : List α} (h : Reduces w w') :
    Reduces (w.map f) (w'.map f) := by
  obtain ⟨u, a, v, z, ha, hw | hw, rfl⟩ := h
  · exact ⟨u.map f, a.map f, v.map f, z.map f, by simpa using ha, Or.inl (by simp [hw]),
      by simp⟩
  · exact ⟨u.map f, a.map f, v.map f, z.map f, by simpa using ha, Or.inr (by simp [hw]),
      by simp⟩

theorem Reduces.subset {w w' : List α} (h : Reduces w w') : ∀ x ∈ w', x ∈ w := by
  obtain ⟨u, a, v, z, ha, hw | hw, rfl⟩ := h <;> intro x hx <;> simp_all <;> tauto

theorem reduces_of_map {f : α → β} {w : List α} {w'' : List β}
    (hf : Set.InjOn f {x | x ∈ w}) (h : Reduces (w.map f) w'') :
    ∃ w', Reduces w w' ∧ w'' = w'.map f := by
  obtain ⟨u, a, v, z, ha, hw | hw, rfl⟩ := h
  · obtain ⟨u', a', v', b', z', rfl, rfl, rfl, rfl, hb, rfl⟩ := map_eq_append5 hw
    have : b' = a' := map_injOn_eq (fun x hx y hy hxy => hf (by simp at hx ⊢; tauto)
      (by simp at hy ⊢; tauto) hxy) hb
    subst this
    refine ⟨u' ++ v' ++ z', ⟨u', b', v', z', by simpa using ha, Or.inl rfl, rfl⟩, by simp⟩
  · obtain ⟨u', a', v', b', z', rfl, rfl, rfl, rfl, hb, rfl⟩ := map_eq_append5 hw
    have : b' = a'.reverse := map_injOn_eq (fun x hx y hy hxy => hf (by simp at hx ⊢; tauto)
      (by simp at hy ⊢; tauto) (by simpa using hxy)) (by rw [hb, List.map_reverse])
    subst this
    refine ⟨u' ++ v' ++ z', ⟨u', a', v', z', by simpa using ha, Or.inr rfl, rfl⟩, by simp⟩

theorem reducesIn_map {f : α → β} {t : ℕ} {w : List α} (hf : Set.InjOn f {x | x ∈ w}) :
    ReducesIn t (w.map f) ↔ ReducesIn t w := by
  induction t generalizing w with
  | zero => simp
  | succ t ih =>
    simp only [reducesIn_succ]
    constructor
    · rintro ⟨w'', h, ht⟩
      obtain ⟨w', h', rfl⟩ := reduces_of_map hf h
      exact ⟨w', h', (ih (hf.mono fun x hx => h'.subset x hx)).1 ht⟩
    · rintro ⟨w', h, ht⟩
      exact ⟨w'.map f, reduces_map h, (ih (hf.mono fun x hx => h.subset x hx)).2 ht⟩

theorem patternIndex_map {f : α → β} {w : List α} (hf : Set.InjOn f {x | x ∈ w}) :
    patternIndex (w.map f) = patternIndex w := by
  unfold patternIndex
  congr 1
  ext t
  exact reducesIn_map hf

theorem SC.map {f : α → β} {w : List α} (h : SC w) : SC (w.map f) := by
  obtain ⟨a, ha, rfl | rfl⟩ := h
  · exact ⟨a.map f, by simpa using ha, Or.inl (by simp)⟩
  · exact ⟨a.map f, by simpa using ha, Or.inr (by simp)⟩

theorem SC.of_map {f : α → β} {w : List α} (hf : Set.InjOn f {x | x ∈ w}) (h : SC (w.map f)) :
    SC w := by
  rw [← reducesIn_one] at h ⊢
  exact (reducesIn_map hf).1 h

/-! ### Deleting symbols from a single chain -/

theorem SC.filter {w : List α} (h : SC w) (p : α → Bool) : w.filter p = [] ∨ SC (w.filter p) := by
  obtain ⟨a, -, rfl | rfl⟩ := h
  · by_cases ha : a.filter p = []
    · left; simp [List.filter_append, ha]
    · right; exact ⟨a.filter p, ha, Or.inl (List.filter_append ..)⟩
  · by_cases ha : a.filter p = []
    · left; simp [List.filter_append, List.filter_reverse, ha]
    · right; exact ⟨a.filter p, ha, Or.inr (by rw [List.filter_append, List.filter_reverse])⟩

end DOW
