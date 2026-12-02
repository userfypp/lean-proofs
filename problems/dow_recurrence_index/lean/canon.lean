module

public import problems.dow_recurrence_index.lean.defs
public import Mathlib.Data.List.Lex
public import Mathlib.Logic.Equiv.Basic

/-!
# Canonical words and leximin words

A word over `ℕ` is *canonical* (`IsCanon`) if its symbols appear for the first time in the order
`0, 1, 2, …`. `canonize` renames the symbols of any word in order of first appearance. A word
over `ℤ⁺` is leximin iff it is a DOW whose symbols, shifted down by one, form a canonical word
(`isLeximin_iff`): if the first new symbol out of order is `a`, swapping `a` with the expected
symbol gives a lexicographically smaller word, and otherwise no permutation does.
-/

@[expose] public section

namespace DOW

/-- `σ` introduces its new symbols in the order `m, m + 1, …`, all smaller symbols being known. -/
def canonAux : ℕ → List ℕ → Bool
  | _, [] => true
  | m, x :: l => if x < m then canonAux m l else if x = m then canonAux (m + 1) l else false

/-- A canonical word: its symbols appear for the first time in the order `0, 1, 2, …`. -/
def IsCanon (σ : List ℕ) : Prop := canonAux 0 σ = true

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Rename the symbols in order of first appearance, `seen` being the symbols already met. -/
def canonizeAux (seen : List α) : List α → List ℕ
  | [] => []
  | x :: l => if x ∈ seen then seen.idxOf x :: canonizeAux seen l
      else seen.length :: canonizeAux (seen ++ [x]) l

/-- Rename the symbols of `w` as `0, 1, 2, …` in order of first appearance. -/
def canonize (w : List α) : List ℕ := canonizeAux [] w

theorem canonAux_canonizeAux (seen l : List α) :
    canonAux seen.length (canonizeAux seen l) = true := by
  induction l generalizing seen with
  | nil => rfl
  | cons x l ih =>
    unfold canonizeAux
    split_ifs with h
    · simp [canonAux, List.idxOf_lt_length_of_mem h, ih]
    · have := ih (seen ++ [x])
      simp only [List.length_append, List.length_singleton] at this
      simp [canonAux, this]

theorem isCanon_canonize (w : List α) : IsCanon (canonize w) :=
  canonAux_canonizeAux [] w

theorem idxOf_map_injOn {g : α → β} {l : List α} {x : α}
    (h : Set.InjOn g {y | y ∈ x :: l}) : (l.map g).idxOf (g x) = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons]
    have ih' := ih (fun y hy z hz e => h (by simp at hy ⊢; tauto) (by simp at hz ⊢; tauto) e)
    by_cases hax : a = x
    · subst hax; simp
    · have : g a ≠ g x := fun e => hax (h (by simp) (by simp) e)
      simp [hax, this, ih']

theorem canonizeAux_map {g : α → β} (seen l : List α)
    (h : Set.InjOn g {y | y ∈ seen ∨ y ∈ l}) :
    canonizeAux (seen.map g) (l.map g) = canonizeAux seen l := by
  induction l generalizing seen with
  | nil => rfl
  | cons x l ih =>
    have hm : g x ∈ seen.map g ↔ x ∈ seen := by
      constructor
      · intro hx
        obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
        rw [h (Or.inl hy) (Or.inr (by simp)) e] at hy; exact hy
      · exact List.mem_map_of_mem
    rw [List.map_cons]
    unfold canonizeAux
    by_cases hx : x ∈ seen
    · rw [ite_eq_left (hm.2 hx), ite_eq_left hx, idxOf_map_injOn, ih]
      · intro y hy z hz e; exact h (by simp at hy ⊢; tauto) (by simp at hz ⊢; tauto) e
      · intro y hy z hz e; exact h (by simp at hy ⊢; tauto) (by simp at hz ⊢; tauto) e
    · rw [ite_eq_right (fun e => hx (hm.1 e)), ite_eq_right hx, List.length_map,
        show seen.map g ++ [g x] = (seen ++ [x]).map g by simp, ih]
      intro y hy z hz e; exact h (by simp at hy ⊢; tauto) (by simp at hz ⊢; tauto) e

/-- Renaming the symbols injectively does not change the canonical form. -/
theorem canonize_map {g : α → β} {w : List α} (h : Set.InjOn g {y | y ∈ w}) :
    canonize (w.map g) = canonize w := by
  unfold canonize
  rw [← canonizeAux_map [] w (by simpa using h)]
  rfl

theorem idxOf_range {m x : ℕ} (h : x < m) : (List.range m).idxOf x = x := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [List.idxOf_append_of_mem (List.mem_range.2 h), ih h]
    · rw [List.idxOf_append_of_notMem (by simp), List.idxOf_cons_self]; simp

theorem canonizeAux_range {m : ℕ} {σ : List ℕ} (h : canonAux m σ = true) :
    canonizeAux (List.range m) σ = σ := by
  induction σ generalizing m with
  | nil => rfl
  | cons x l ih =>
    unfold canonAux at h
    unfold canonizeAux
    split_ifs at h with h1 h2
    · rw [ite_eq_left (List.mem_range.2 h1), idxOf_range h1, ih h]
    · subst h2
      rw [ite_eq_right (by simp), List.length_range, ← List.range_succ, ih h]

theorem IsCanon.canonize_eq {σ : List ℕ} (h : IsCanon σ) : canonize σ = σ :=
  canonizeAux_range h

/-- `canonize w` is `w` renamed by a map injective on its symbols. -/
theorem canonizeAux_eq_map (seen l : List α) (hs : seen.Nodup) :
    ∃ h : α → ℕ, (∀ x ∈ seen, h x = seen.idxOf x) ∧ Set.InjOn h {y | y ∈ seen ∨ y ∈ l} ∧
      canonizeAux seen l = l.map h := by
  induction l generalizing seen with
  | nil =>
    refine ⟨fun x => seen.idxOf x, fun _ _ => rfl, ?_, rfl⟩
    intro x hx y hy e
    simp only [List.not_mem_nil, or_false, Set.mem_ofPred_eq] at hx hy
    exact (List.idxOf_inj hx).1 e
  | cons x l ih =>
    unfold canonizeAux
    by_cases hx : x ∈ seen
    · obtain ⟨h, h1, h2, h3⟩ := ih seen hs
      refine ⟨h, h1, ?_, by rw [ite_eq_left hx, h3, List.map_cons, h1 x hx]⟩
      intro y hy z hz e
      refine h2 ?_ ?_ e
      · simp at hy ⊢; rcases hy with hy | rfl | hy <;> tauto
      · simp at hz ⊢; rcases hz with hz | rfl | hz <;> tauto
    · obtain ⟨h, h1, h2, h3⟩ := ih (seen ++ [x])
        (by simp [List.nodup_append, hs]; intro a ha e; exact hx (e ▸ ha))
      refine ⟨h, fun y hy => ?_, ?_, ?_⟩
      · rw [h1 y (by simp [hy]), List.idxOf_append_of_mem hy]
      · intro y hy z hz e
        refine h2 ?_ ?_ e
        · simp at hy ⊢; rcases hy with hy | rfl | hy <;> tauto
        · simp at hz ⊢; rcases hz with hz | rfl | hz <;> tauto
      · rw [ite_eq_right hx, h3, List.map_cons, h1 x (by simp), List.idxOf_append_of_notMem hx]
        simp

theorem canonize_eq_map (w : List α) :
    ∃ h : α → ℕ, Set.InjOn h {y | y ∈ w} ∧ canonize w = w.map h := by
  obtain ⟨h, -, h2, h3⟩ := canonizeAux_eq_map [] w List.nodup_nil
  exact ⟨h, fun x hx y hy e => h2 (Or.inr hx) (Or.inr hy) e, h3⟩

/-! ### Renaming DOWs -/

theorem count_map_injOn {g : α → β} {w : List α} (h : Set.InjOn g {y | y ∈ w}) {a : α}
    (ha : a ∈ w) : (w.map g).count (g a) = w.count a := by
  rw [List.count_eq_length_filter, List.count_eq_length_filter, List.filter_map,
    List.length_map]
  congr 1
  apply List.filter_congr
  intro x hx
  simp only [Function.comp_apply]
  by_cases e : x = a
  · simp [e]
  · have : g x ≠ g a := fun h' => e (h hx ha h')
    simp [e, this]

theorem IsDOW.map_injOn {g : α → β} {w : List α} (hw : IsDOW w) (h : Set.InjOn g {y | y ∈ w}) :
    IsDOW (w.map g) := by
  intro b hb
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
  rw [count_map_injOn h ha, hw a ha]

theorem size_map_injOn {g : α → β} {w : List α} (h : Set.InjOn g {y | y ∈ w}) :
    size (w.map g) = size w := by
  unfold size
  rw [← List.toFinset_coe, ← Multiset.map_coe, Multiset.toFinset_map, List.toFinset_coe,
    Finset.card_image_of_injOn (by simpa using h)]

/-! ### Leximin words -/

theorem not_lex_of_canonAux : ∀ (u : List ℕ+) (m : ℕ) (f : Equiv.Perm ℕ+),
    canonAux m (u.map PNat.natPred) = true → (∀ x : ℕ+, x.natPred < m → f x = x) →
    ¬ List.Lex (· < ·) (u.map f) u := by
  intro u
  induction u with
  | nil => intro m f _ _ h; cases h
  | cons a u ih =>
    intro m f hc hf hlex
    simp only [List.map_cons, canonAux] at hc hlex
    split_ifs at hc with h1 h2
    · rw [hf a h1, List.lex_cons_iff] at hlex
      exact ih m f hc hf hlex
    · generalize hb : f a = b at hlex
      rcases hlex with _ | ⟨hlt⟩ | ⟨hlex⟩
      · have : (f a).natPred < m := by
          rw [← h2, hb]; exact Nat.sub_lt_sub_right b.pos hlt
        have := hf _ this
        have e := f.injective this
        rw [hb] at e; rw [e] at hlt
        exact lt_irrefl _ hlt
      · have hfa : f a = a := hb
        exact ih (m + 1) f hc (fun x hx => by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | hx
          · exact hf x hx
          · rw [show x = a from PNat.natPred_injective (hx.trans h2.symm), hfa]) hlex

theorem lex_of_canonAux : ∀ (u : List ℕ+) (m : ℕ),
    canonAux m (u.map PNat.natPred) = false →
    ∃ f : Equiv.Perm ℕ+, (∀ x : ℕ+, x.natPred < m → f x = x) ∧ List.Lex (· < ·) (u.map f) u := by
  intro u
  induction u with
  | nil => intro m h; simp [canonAux] at h
  | cons a u ih =>
    intro m hc
    simp only [List.map_cons, canonAux] at hc
    split_ifs at hc with h1 h2
    · obtain ⟨f, hf, hl⟩ := ih m hc
      refine ⟨f, hf, ?_⟩
      rw [List.map_cons, hf a h1]; exact List.Lex.cons hl
    · obtain ⟨f, hf, hl⟩ := ih (m + 1) hc
      refine ⟨f, fun x hx => hf x (by omega), ?_⟩
      rw [List.map_cons, hf a (by omega)]; exact List.Lex.cons hl
    · refine ⟨Equiv.swap a (Nat.succPNat m), fun x hx => ?_, ?_⟩
      · apply Equiv.swap_apply_of_ne_of_ne
        · rintro rfl; omega
        · rintro rfl; simp at hx
      · rw [List.map_cons, Equiv.swap_apply_left]
        apply List.Lex.rel
        rw [← PNat.coe_lt_coe, Nat.succPNat_coe, ← PNat.natPred_add_one a]
        omega

/-- **Leximin words** are the DOWs whose symbols appear first in the order `1, 2, 3, …`. -/
theorem isLeximin_iff (w : List ℕ+) : IsLeximin w ↔ IsDOW w ∧ IsCanon (w.map PNat.natPred) := by
  unfold IsLeximin IsCanon
  apply and_congr Iff.rfl
  constructor
  · intro h
    by_contra hc
    obtain ⟨f, -, hl⟩ := lex_of_canonAux w 0 (by simpa using hc)
    exact h f hl
  · intro hc f
    exact not_lex_of_canonAux w 0 f hc (fun x hx => absurd hx (Nat.not_lt_zero _))

end DOW
