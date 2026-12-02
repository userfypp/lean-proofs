module

public import problems.dow_recurrence_index.lean.reduction
public import problems.dow_recurrence_index.lean.adj

/-!
# Skeletons and their expansions

A *typed skeleton* is a DOW `σ` over chain labels `c ∈ ℕ` with a type `t c ∈ {P, N, 1}` and a
length `ℓ c` for each label. Its *expansion* replaces the two occurrences of `c` by two blocks of
`ℓ c` symbols `(c, 0), …, (c, ℓ c - 1)`: both forward if `t c ≠ N`, and the second one backward
if `t c = N`. So each label becomes a chain of `ℓ c` chords, parallel or nested.

We work with the list `occ σ` of *occurrences* `(c, j, s)`, where `s` records whether this is
the second occurrence of the symbol `(c, j)`; the expansion is its image under `Occ.sym`.
-/

@[expose] public section

namespace DOW

/-- The type of a chain: parallel, nested or a single chord. -/
inductive Ty | P | N | one
  deriving DecidableEq

/-- An occurrence of a symbol: label, index in the chain, and whether it is the second
occurrence. -/
abbrev Occ := ℕ × ℕ × Bool

/-- The symbol of an occurrence. -/
def Occ.sym (o : Occ) : ℕ × ℕ := (o.1, o.2.1)

/-- The other occurrence of the same symbol. -/
def Occ.oth (o : Occ) : Occ := (o.1, o.2.1, !o.2.2)

@[simp] theorem Occ.oth_oth (o : Occ) : o.oth.oth = o := by simp [Occ.oth]
@[simp] theorem Occ.sym_oth (o : Occ) : o.oth.sym = o.sym := rfl
@[simp] theorem Occ.oth_ne (o : Occ) : o.oth ≠ o := by
  obtain ⟨a, j, s⟩ := o; cases s <;> simp [Occ.oth]
theorem Occ.eq_oth_of_sym {o o' : Occ} (h : o.sym = o'.sym) (hne : o ≠ o') : o' = o.oth := by
  obtain ⟨a, j, s⟩ := o; obtain ⟨a', j', s'⟩ := o'
  simp only [Occ.sym, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  cases s <;> cases s' <;> simp_all [Occ.oth]
theorem Occ.oth_injective : Function.Injective Occ.oth := fun a b h => by
  rw [← Occ.oth_oth a, h, Occ.oth_oth]

section defs

variable (t : ℕ → Ty) (ℓ : ℕ → ℕ)

/-- A forward block: `(c, 0, s), …, (c, ℓ c - 1, s)`. -/
def fwd (c : ℕ) (s : Bool) : List Occ := (List.range (ℓ c)).map fun j => (c, j, s)

/-- The block of label `c`: forward, except the second block of a nested chain. -/
def blk (c : ℕ) (s : Bool) : List Occ :=
  if s = true ∧ t c = .N then (fwd ℓ c s).reverse else fwd ℓ c s

/-- The blocks of the expansion of `σ`, given the labels `seen` already met. -/
def blocks : List ℕ → List ℕ → List (List Occ)
  | _, [] => []
  | seen, c :: σ => blk t ℓ c (decide (c ∈ seen)) :: blocks (c :: seen) σ

/-- The occurrence list of the expansion. -/
def occ (σ : List ℕ) : List Occ := (blocks t ℓ [] σ).flatten

/-- The expansion of the typed skeleton `σ` with lengths `ℓ`. -/
def expand (σ : List ℕ) : List (ℕ × ℕ) := (occ t ℓ σ).map Occ.sym

/-- Admissible lengths: `1` for a single chord, at least `2` for a parallel or nested chain. -/
def Adm (σ : List ℕ) : Prop := ∀ c ∈ σ, (t c = .one → ℓ c = 1) ∧ (t c ≠ .one → 2 ≤ ℓ c)

end defs

variable {t : ℕ → Ty} {ℓ : ℕ → ℕ}

theorem Adm.pos {σ : List ℕ} (h : Adm t ℓ σ) {c : ℕ} (hc : c ∈ σ) : 1 ≤ ℓ c := by
  by_cases ht : t c = .one
  · rw [(h c hc).1 ht]
  · have := (h c hc).2 ht; omega

theorem mem_fwd {c : ℕ} {s : Bool} {o : Occ} :
    o ∈ fwd ℓ c s ↔ o.1 = c ∧ o.2.1 < ℓ c ∧ o.2.2 = s := by
  obtain ⟨a, j, s'⟩ := o
  simp only [fwd, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl, rfl⟩; exact ⟨rfl, hj, rfl⟩
  · rintro ⟨rfl, hj, rfl⟩; exact ⟨j, hj, rfl, rfl, rfl⟩

theorem mem_blk {c : ℕ} {s : Bool} {o : Occ} :
    o ∈ blk t ℓ c s ↔ o.1 = c ∧ o.2.1 < ℓ c ∧ o.2.2 = s := by
  unfold blk; split_ifs <;> simp [mem_fwd]

theorem blk_false (c : ℕ) : blk t ℓ c false = fwd ℓ c false := by simp [blk]

theorem blk_ne_nil {c : ℕ} {s : Bool} (h : 1 ≤ ℓ c) : blk t ℓ c s ≠ [] := by
  intro h'
  have : (c, 0, s) ∈ blk t ℓ c s := mem_blk.2 ⟨rfl, h, rfl⟩
  simp [h'] at this

theorem length_blk (c : ℕ) (s : Bool) : (blk t ℓ c s).length = ℓ c := by
  unfold blk fwd; split_ifs <;> simp

theorem fwd_nodup (c : ℕ) (s : Bool) : (fwd ℓ c s).Nodup := by
  unfold fwd
  exact (List.nodup_range).map (fun a b h => by simpa using h)

theorem blk_nodup (c : ℕ) (s : Bool) : (blk t ℓ c s).Nodup := by
  unfold blk; split_ifs
  · exact List.nodup_reverse.2 (fwd_nodup c s)
  · exact fwd_nodup c s

@[simp] theorem blocks_nil (seen : List ℕ) : blocks t ℓ seen [] = [] := rfl
@[simp] theorem blocks_cons (seen : List ℕ) (c : ℕ) (σ : List ℕ) :
    blocks t ℓ seen (c :: σ) = blk t ℓ c (decide (c ∈ seen)) :: blocks t ℓ (c :: seen) σ := rfl

theorem blocks_congr {σ s₁ s₂ : List ℕ} (h : ∀ c ∈ σ, c ∈ s₁ ↔ c ∈ s₂) :
    blocks t ℓ s₁ σ = blocks t ℓ s₂ σ := by
  induction σ generalizing s₁ s₂ with
  | nil => rfl
  | cons c σ ih =>
    simp only [blocks_cons]
    rw [show decide (c ∈ s₁) = decide (c ∈ s₂) from by simp [h c (by simp)]]
    congr 1
    exact ih (fun a ha => by simp [h a (by simp [ha])])

theorem blocks_append (seen l₁ l₂ : List ℕ) :
    blocks t ℓ seen (l₁ ++ l₂) = blocks t ℓ seen l₁ ++ blocks t ℓ (l₁.reverse ++ seen) l₂ := by
  induction l₁ generalizing seen with
  | nil => rfl
  | cons c l ih =>
    simp only [List.cons_append, blocks_cons, ih, List.reverse_cons, List.append_assoc,
      List.nil_append]

@[simp] theorem length_blocks (seen σ : List ℕ) : (blocks t ℓ seen σ).length = σ.length := by
  induction σ generalizing seen with
  | nil => rfl
  | cons c σ ih => simp [ih]

theorem getElem_blocks (seen σ : List ℕ) (k : ℕ) (hk : k < (blocks t ℓ seen σ).length) :
    (blocks t ℓ seen σ)[k] = blk t ℓ (σ[k]'(by simpa using hk))
      (decide (σ[k]'(by simpa using hk) ∈ seen ∨ σ[k]'(by simpa using hk) ∈ σ.take k)) := by
  induction σ generalizing seen k with
  | nil => simp at hk
  | cons c σ ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [blocks_cons, List.getElem_cons_succ, ih, List.take_succ_cons, List.mem_cons]
      congr 2
      simp only [eq_iff_iff]
      tauto

theorem label_mem_of_mem_blocks {seen σ : List ℕ} {o : Occ}
    (h : o ∈ (blocks t ℓ seen σ).flatten) : o.1 ∈ σ := by
  induction σ generalizing seen with
  | nil => simp at h
  | cons c σ ih =>
    simp only [blocks_cons, List.flatten_cons, List.mem_append] at h
    rcases h with h | h
    · simp [(mem_blk.1 h).1]
    · simp [ih h]

theorem filter_blocks (c : ℕ) {σ s₁ s₂ : List ℕ} (h : ∀ a, a ≠ c → (a ∈ s₁ ↔ a ∈ s₂)) :
    (blocks t ℓ s₁ σ).flatten.filter (fun o => o.1 != c) =
      (blocks t ℓ s₂ (σ.filter (fun a => a != c))).flatten := by
  induction σ generalizing s₁ s₂ with
  | nil => rfl
  | cons a σ ih =>
    simp only [blocks_cons, List.flatten_cons, List.filter_append, List.filter_cons]
    by_cases hac : a = c
    · subst hac
      have : (blk t ℓ a (decide (a ∈ s₁))).filter (fun o => o.1 != a) = [] := by
        rw [List.filter_eq_nil_iff]
        intro o ho; simp [(mem_blk.1 ho).1]
      simp only [this, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      exact ih (fun b hb => by simp [hb, h b hb])
    · have : (blk t ℓ a (decide (a ∈ s₁))).filter (fun o => o.1 != c) =
          blk t ℓ a (decide (a ∈ s₁)) := by
        rw [List.filter_eq_self]
        intro o ho; simp [(mem_blk.1 ho).1, hac]
      simp only [this, bne_iff_ne, ne_eq, hac, not_false_eq_true, decide_true, ↓reduceIte,
        blocks_cons, List.flatten_cons]
      rw [show decide (a ∈ s₁) = decide (a ∈ s₂) from by simp [h a hac]]
      congr 1
      exact ih (fun b hb => by simp [hb, h b hb])

theorem occ_filter (σ : List ℕ) (c : ℕ) :
    occ t ℓ (σ.filter (fun a => a != c)) = (occ t ℓ σ).filter (fun o => o.1 != c) :=
  (filter_blocks c (fun _ _ => Iff.rfl)).symm

theorem expand_filter (σ : List ℕ) (c : ℕ) :
    expand t ℓ (σ.filter (fun a => a != c)) = (expand t ℓ σ).filter (fun x => x.1 != c) := by
  simp only [expand, occ_filter, List.filter_map]
  rfl

/-! ### DOWs of labels -/

theorem two_le_count {l : List ℕ} {i j : ℕ} (hij : i < j) (hj : j < l.length)
    (e : l[i] = l[j]) : 2 ≤ l.count l[i] := by
  generalize hc : l[i] = c
  have hmi : c ∈ l.take j := List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp [← hc]⟩
  have hmj : c ∈ l.drop j := List.mem_iff_getElem.2 ⟨0, by simp; omega, by simp [← hc, e]⟩
  rw [← List.take_append_drop j l, List.count_append]
  have := List.count_pos_iff.2 hmi
  have := List.count_pos_iff.2 hmj
  omega

theorem three_le_count {l : List ℕ} {h i j : ℕ} (hhi : h < i) (hij : i < j) (hj : j < l.length)
    (e1 : l[h] = l[i]) (e2 : l[i] = l[j]) : 3 ≤ l.count l[i] := by
  have h2 : 2 ≤ (l.take j).count l[i] := by
    have := two_le_count (l := l.take j) (i := h) (j := i) hhi (by simp; omega)
      (by simpa using e1)
    simpa [List.getElem_take, e1] using this
  generalize hc : l[i] = c at h2
  have hmj : c ∈ l.drop j := List.mem_iff_getElem.2 ⟨0, by simp; omega, by simp [← hc, e2]⟩
  rw [← List.take_append_drop j l, List.count_append]
  have := List.count_pos_iff.2 hmj
  omega

/-- In a DOW, the first occurrence of a symbol is not preceded by it, and the second is. -/
theorem IsDOW.flag {σ : List ℕ} (hσ : IsDOW σ) {i j : ℕ} (hij : i < j) (hj : j < σ.length)
    (e : σ[i] = σ[j]) : σ[i] ∉ σ.take i ∧ σ[j] ∈ σ.take j := by
  constructor
  · intro hm
    obtain ⟨h, hh, eh⟩ := List.mem_iff_getElem.1 hm
    simp only [List.length_take] at hh
    simp only [List.getElem_take] at eh
    have := three_le_count (l := σ) (h := h) (i := i) (j := j) (by omega) hij hj eh e
    rw [hσ _ (List.getElem_mem _)] at this
    omega
  · exact List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp [e]⟩

/-- Two positions of a DOW with the same label and the same flag are equal. -/
theorem IsDOW.pos_eq {σ : List ℕ} (hσ : IsDOW σ) {i j : ℕ} (hi : i < σ.length)
    (hj : j < σ.length) (e : σ[i] = σ[j]) (hf : σ[i] ∈ σ.take i ↔ σ[j] ∈ σ.take j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have := hσ.flag h hj e; tauto
  · exact h
  · have := hσ.flag h hi e.symm; tauto

/-- The decomposition `σ = σ₁ c σ₂ c σ₃` of a DOW at a label `c`. -/
theorem IsDOW.split {σ : List ℕ} (hσ : IsDOW σ) {c : ℕ} (hc : c ∈ σ) :
    ∃ σ₁ σ₂ σ₃, σ = σ₁ ++ c :: σ₂ ++ c :: σ₃ ∧ c ∉ σ₁ ∧ c ∉ σ₂ ∧ c ∉ σ₃ := by
  have h2 := hσ c hc
  obtain ⟨s, u, rfl⟩ := List.append_of_mem hc
  simp only [List.count_append, List.count_cons_self] at h2
  by_cases hs : c ∈ s
  · obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hs
    simp only [List.count_append, List.count_cons_self] at h2
    refine ⟨s₁, s₂, u, by simp, ?_, ?_, ?_⟩ <;> rw [← List.count_eq_zero] <;> omega
  · have hs0 : s.count c = 0 := List.count_eq_zero.2 hs
    have hu : c ∈ u := List.count_pos_iff.1 (by omega)
    obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem hu
    simp only [List.count_append, List.count_cons_self] at h2
    refine ⟨s, u₁, u₂, by simp, hs, ?_, ?_⟩ <;> rw [← List.count_eq_zero] <;> omega

theorem IsDOW.filter {σ : List ℕ} (hσ : IsDOW σ) (p : ℕ → Bool) : IsDOW (σ.filter p) := by
  intro a ha
  rw [List.mem_filter] at ha
  rw [List.count_filter ha.2]
  exact hσ a ha.1

/-! ### Membership and duplicates -/

/-- The flag of position `k` of `σ`: whether it is a second occurrence. -/
def flagAt (σ : List ℕ) (k : ℕ) (hk : k < σ.length) : Bool := decide (σ[k] ∈ σ.take k)

theorem getElem_blocks_nil (σ : List ℕ) (k : ℕ) (hk : k < (blocks t ℓ [] σ).length) :
    (blocks t ℓ [] σ)[k] = blk t ℓ (σ[k]'(by simpa using hk)) (flagAt σ k (by simpa using hk)) := by
  rw [getElem_blocks]; simp [flagAt]

theorem mem_blocks_getElem {σ : List ℕ} {k : ℕ} (hk : k < (blocks t ℓ [] σ).length) {o : Occ} :
    o ∈ (blocks t ℓ [] σ)[k] ↔
      o.1 = σ[k]'(by simpa using hk) ∧ o.2.1 < ℓ o.1 ∧ o.2.2 = flagAt σ k (by simpa using hk) := by
  rw [getElem_blocks_nil, mem_blk]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h1 ▸ h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h1 ▸ h2, h3⟩

/-- An occurrence lies in at most one block. -/
theorem IsDOW.blocks_unique {σ : List ℕ} (hσ : IsDOW σ) {i j : ℕ}
    (hi : i < (blocks t ℓ [] σ).length) (hj : j < (blocks t ℓ [] σ).length) {o : Occ}
    (h1 : o ∈ (blocks t ℓ [] σ)[i]) (h2 : o ∈ (blocks t ℓ [] σ)[j]) : i = j := by
  rw [mem_blocks_getElem] at h1 h2
  simp only [length_blocks] at hi hj
  refine hσ.pos_eq hi hj (h1.1.symm.trans h2.1) ?_
  have := h1.2.2.symm.trans h2.2.2
  simp only [flagAt, decide_eq_decide] at this
  exact this

theorem blocks_ne_nil {σ : List ℕ} (hadm : Adm t ℓ σ) :
    ∀ b ∈ blocks t ℓ [] σ, b ≠ [] := by
  intro b hb
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb
  rw [getElem_blocks_nil]
  exact blk_ne_nil (hadm.pos (List.getElem_mem _))

theorem IsDOW.occ_nodup {σ : List ℕ} (hσ : IsDOW σ) : (occ t ℓ σ).Nodup := by
  unfold occ
  rw [List.nodup_flatten]
  constructor
  · intro b hb
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb
    rw [getElem_blocks_nil]; exact blk_nodup _ _
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.disjoint_left]
    intro o h1 h2
    have := hσ.blocks_unique hi hj h1 h2
    omega

theorem mem_occ {σ : List ℕ} {o : Occ} :
    o ∈ occ t ℓ σ ↔ ∃ k, ∃ hk : k < (blocks t ℓ [] σ).length, o ∈ (blocks t ℓ [] σ)[k] := by
  unfold occ
  rw [List.mem_flatten]
  constructor
  · rintro ⟨b, hb, ho⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb
    exact ⟨k, hk, ho⟩
  · rintro ⟨k, hk, ho⟩
    exact ⟨_, List.getElem_mem hk, ho⟩

/-- In a DOW `σ`, each label occurs at a position with flag `false` and one with `true`. -/
theorem IsDOW.exists_pos {σ : List ℕ} (hσ : IsDOW σ) {c : ℕ} (hc : c ∈ σ) (s : Bool) :
    ∃ k, ∃ hk : k < σ.length, σ[k] = c ∧ flagAt σ k hk = s := by
  obtain ⟨σ₁, σ₂, σ₃, rfl, h1, h2, h3⟩ := hσ.split hc
  cases s
  · refine ⟨σ₁.length, by simp, by simp, ?_⟩
    simp [flagAt, h1]
  · refine ⟨(σ₁ ++ c :: σ₂).length, by simp, by simp, ?_⟩
    unfold flagAt
    rw [decide_eq_true_iff]
    have e : (σ₁ ++ c :: σ₂ ++ c :: σ₃)[(σ₁ ++ c :: σ₂).length]'(by simp) = c := by simp
    rw [e, List.take_left]; simp

theorem IsDOW.mem_occ_iff {σ : List ℕ} (hσ : IsDOW σ) {o : Occ} :
    o ∈ occ t ℓ σ ↔ o.1 ∈ σ ∧ o.2.1 < ℓ o.1 := by
  rw [mem_occ]
  constructor
  · rintro ⟨k, hk, ho⟩
    rw [mem_blocks_getElem] at ho
    exact ⟨ho.1 ▸ List.getElem_mem _, ho.2.1⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨k, hk, e, hf⟩ := hσ.exists_pos h1 o.2.2
    exact ⟨k, by simpa using hk, (mem_blocks_getElem _).2 ⟨e.symm, h2, hf.symm⟩⟩

theorem IsDOW.oth_mem {σ : List ℕ} (hσ : IsDOW σ) {o : Occ} (h : o ∈ occ t ℓ σ) :
    o.oth ∈ occ t ℓ σ := by
  rw [hσ.mem_occ_iff] at h ⊢; exact h

/-- The expansion of a DOW is a DOW. -/
theorem IsDOW.expand {σ : List ℕ} (hσ : IsDOW σ) : IsDOW (expand t ℓ σ) := by
  intro x hx
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hx
  unfold DOW.expand
  rw [List.count_eq_length_filter, List.filter_map, List.length_map]
  set L := (occ t ℓ σ).filter ((fun x => x == o.sym) ∘ Occ.sym)
  have hnd : L.Nodup := hσ.occ_nodup.filter _
  have hsub : L.toFinset = {o, o.oth} := by
    ext y
    simp only [L, List.mem_toFinset, List.mem_filter, Function.comp_apply, beq_iff_eq,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hy⟩
      by_cases hyo : y = o
      · exact Or.inl hyo
      · exact Or.inr (Occ.eq_oth_of_sym hy.symm (Ne.symm hyo))
    · rintro (rfl | rfl)
      · exact ⟨ho, rfl⟩
      · exact ⟨hσ.oth_mem ho, rfl⟩
  rw [← List.toFinset_card_of_nodup hnd, hsub, Finset.card_pair (Occ.oth_ne o).symm]

/-! ### Deleting a chain is a reduction -/

theorem blk_true_sym (c : ℕ) :
    (blk t ℓ c true).map Occ.sym = (blk t ℓ c false).map Occ.sym ∨
      (blk t ℓ c true).map Occ.sym = ((blk t ℓ c false).map Occ.sym).reverse := by
  have : (fwd ℓ c true).map Occ.sym = (fwd ℓ c false).map Occ.sym := by
    simp [fwd, Occ.sym, Function.comp_def]
  rw [blk_false]
  unfold blk
  split_ifs
  · right; rw [List.map_reverse, this]
  · left; exact this

/-- Deleting the symbols of a chain `c` of the expansion is a reduction. -/
theorem reduces_expand_filter {σ : List ℕ} (hσ : IsDOW σ) (hadm : Adm t ℓ σ) {c : ℕ}
    (hc : c ∈ σ) : Reduces (expand t ℓ σ) (expand t ℓ (σ.filter (fun a => a != c))) := by
  obtain ⟨σ₁, σ₂, σ₃, rfl, h1, h2, h3⟩ := hσ.split hc
  set X₁ := (blocks t ℓ [] σ₁).flatten
  set X₂ := (blocks t ℓ (c :: σ₁.reverse) σ₂).flatten
  set X₃ := (blocks t ℓ (c :: (σ₂.reverse ++ c :: σ₁.reverse)) σ₃).flatten
  have hocc : occ t ℓ (σ₁ ++ c :: σ₂ ++ c :: σ₃) =
      X₁ ++ blk t ℓ c false ++ X₂ ++ blk t ℓ c true ++ X₃ := by
    simp only [occ, List.append_assoc, List.cons_append, blocks_append, blocks_cons,
      List.flatten_append, List.flatten_cons, X₁, X₂, X₃, List.mem_append,
      List.mem_reverse, List.mem_cons, List.append_nil, true_or, or_true,
      decide_true, h1]
    simp
  have hfree : ∀ X : List Occ, (∀ o ∈ X, o.1 ≠ c) → X.filter (fun o => o.1 != c) = X :=
    fun X hX => List.filter_eq_self.2 (fun o ho => by simp [hX o ho])
  have hX₁ := hfree X₁ (fun o ho => fun e => h1 (e ▸ label_mem_of_mem_blocks ho))
  have hX₂ := hfree X₂ (fun o ho => fun e => h2 (e ▸ label_mem_of_mem_blocks ho))
  have hX₃ := hfree X₃ (fun o ho => fun e => h3 (e ▸ label_mem_of_mem_blocks ho))
  have hb : ∀ s, (blk t ℓ c s).filter (fun o => o.1 != c) = [] := fun s =>
    List.filter_eq_nil_iff.2 (fun o ho => by simp [(mem_blk.1 ho).1])
  have hpos : 1 ≤ ℓ c := hadm.pos (by simp)
  unfold expand
  rw [occ_filter, hocc]
  simp only [List.filter_append, hX₁, hX₂, hX₃, hb, List.append_nil, List.map_append]
  refine ⟨X₁.map Occ.sym, (blk t ℓ c false).map Occ.sym, X₂.map Occ.sym, X₃.map Occ.sym,
    by simpa using blk_ne_nil hpos, ?_, rfl⟩
  rcases blk_true_sym (t := t) (ℓ := ℓ) c with e | e
  · left; rw [e]
  · right; rw [e]

end DOW
