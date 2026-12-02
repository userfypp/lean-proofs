module

public import problems.dow_recurrence_index.lean.skeleton
public import Mathlib.Data.List.GetD

/-!
# Successor pairs across blocks

Two adjacent occurrences `x y` of a DOW form a *link* (`OLink`) if they belong to different
symbols and the other occurrences of their symbols are adjacent too: then the chords of `x` and
`y` are successors, parallel or nested.

`bdryB σ t k` decides, from the typed skeleton alone, whether the last occurrence of block `k`
and the first occurrence of block `k + 1` of the expansion can form a link: the two labels must
be adjacent again elsewhere in `σ`, in the same order and with types `P` or `1` (parallel), or in
the reverse order with types `N` or `1` (nested). The main result, `bdryB_of_olink`, says that a
link across a block boundary forces `bdryB`, whatever the lengths. A skeleton is *valid* if no
boundary satisfies `bdryB`; then the blocks are exactly the maximal chains.
-/

@[expose] public section

namespace DOW

/-- A link between adjacent occurrences `x y` of `O`. -/
def OLink (O : List Occ) (x y : Occ) : Prop :=
  Adj O x y ∧ x.sym ≠ y.sym ∧ (Adj O x.oth y.oth ∨ Adj O y.oth x.oth)

/-- The label pair at `k` reappears at `m` in the same order. -/
def bdryP (σ : List ℕ) (k m : ℕ) : Bool :=
  m != k && σ.getD m 0 == σ.getD k 0 && σ.getD (m + 1) 0 == σ.getD (k + 1) 0

/-- The label pair at `k` reappears at `m` in the reverse order. -/
def bdryN (σ : List ℕ) (k m : ℕ) : Bool :=
  m != k + 1 && m + 1 != k && σ.getD m 0 == σ.getD (k + 1) 0 && σ.getD (m + 1) 0 == σ.getD k 0

/-- The boundary between blocks `k` and `k + 1` can carry a successor pair. -/
def bdryB (σ : List ℕ) (t : ℕ → Ty) (k : ℕ) : Bool :=
  decide (k + 1 < σ.length) && σ.getD k 0 != σ.getD (k + 1) 0 &&
    ((t (σ.getD k 0) != .N && t (σ.getD (k + 1) 0) != .N &&
        (List.range (σ.length - 1)).any (bdryP σ k)) ||
      (t (σ.getD k 0) != .P && t (σ.getD (k + 1) 0) != .P &&
        (List.range (σ.length - 1)).any (bdryN σ k)))

/-- A valid typed skeleton: no block boundary can carry a successor pair. -/
def validB (σ : List ℕ) (t : ℕ → Ty) : Bool :=
  (List.range σ.length).all fun k => !bdryB σ t k

theorem anyP_iff {σ : List ℕ} {k : ℕ} (hk : k + 1 < σ.length) :
    (List.range (σ.length - 1)).any (bdryP σ k) = true ↔
    ∃ m, ∃ hm : m + 1 < σ.length, m ≠ k ∧ σ[m] = σ[k] ∧ σ[m + 1] = σ[k + 1] := by
  have e1 : σ.getD k 0 = σ[k] := List.getD_eq_getElem _ _ (by omega)
  have e2 : σ.getD (k + 1) 0 = σ[k + 1] := List.getD_eq_getElem _ _ hk
  simp only [List.any_eq_true, List.mem_range, bdryP, Bool.and_eq_true, bne_iff_ne,
    beq_iff_eq, e1, e2]
  constructor
  · rintro ⟨m, hm, ⟨h1, h2⟩, h3⟩
    refine ⟨m, by omega, h1, ?_, ?_⟩
    · rwa [List.getD_eq_getElem _ _ (by omega)] at h2
    · rwa [List.getD_eq_getElem _ _ (by omega)] at h3
  · rintro ⟨m, hm, h1, h2, h3⟩
    refine ⟨m, by omega, ⟨h1, ?_⟩, ?_⟩
    · rwa [List.getD_eq_getElem _ _ (by omega)]
    · rwa [List.getD_eq_getElem _ _ (by omega)]

theorem anyN_iff {σ : List ℕ} {k : ℕ} (hk : k + 1 < σ.length) :
    (List.range (σ.length - 1)).any (bdryN σ k) = true ↔
    ∃ m, ∃ hm : m + 1 < σ.length, m ≠ k + 1 ∧ m + 1 ≠ k ∧ σ[m] = σ[k + 1] ∧
      σ[m + 1] = σ[k] := by
  have e1 : σ.getD k 0 = σ[k] := List.getD_eq_getElem _ _ (by omega)
  have e2 : σ.getD (k + 1) 0 = σ[k + 1] := List.getD_eq_getElem _ _ hk
  simp only [List.any_eq_true, List.mem_range, bdryN, Bool.and_eq_true, bne_iff_ne,
    beq_iff_eq, e1, e2]
  constructor
  · rintro ⟨m, hm, ⟨⟨h1, h1'⟩, h2⟩, h3⟩
    refine ⟨m, by omega, h1, h1', ?_, ?_⟩
    · rwa [List.getD_eq_getElem _ _ (by omega)] at h2
    · rwa [List.getD_eq_getElem _ _ (by omega)] at h3
  · rintro ⟨m, hm, h1, h1', h2, h3⟩
    refine ⟨m, by omega, ⟨⟨h1, h1'⟩, ?_⟩, ?_⟩
    · rwa [List.getD_eq_getElem _ _ (by omega)]
    · rwa [List.getD_eq_getElem _ _ (by omega)]

theorem bdryB_iff {σ : List ℕ} {t : ℕ → Ty} {k : ℕ} (hk : k + 1 < σ.length) :
    bdryB σ t k = true ↔ σ[k] ≠ σ[k + 1] ∧
      ((t σ[k] ≠ .N ∧ t σ[k + 1] ≠ .N ∧
          ∃ m, ∃ hm : m + 1 < σ.length, m ≠ k ∧ σ[m] = σ[k] ∧ σ[m + 1] = σ[k + 1]) ∨
        (t σ[k] ≠ .P ∧ t σ[k + 1] ≠ .P ∧
          ∃ m, ∃ hm : m + 1 < σ.length, m ≠ k + 1 ∧ m + 1 ≠ k ∧ σ[m] = σ[k + 1] ∧
            σ[m + 1] = σ[k])) := by
  have e1 : σ.getD k 0 = σ[k] := List.getD_eq_getElem _ _ (by omega)
  have e2 : σ.getD (k + 1) 0 = σ[k + 1] := List.getD_eq_getElem _ _ hk
  have hP := anyP_iff (σ := σ) hk
  have hN := anyN_iff (σ := σ) hk
  unfold bdryB
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, hP, hN,
    e1, e2, hk, true_and, and_assoc]

theorem validB_iff {σ : List ℕ} {t : ℕ → Ty} :
    validB σ t = true ↔ ∀ k, bdryB σ t k = false := by
  unfold validB
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_eq_eq_not, Bool.not_true]
  constructor
  · intro h k
    by_cases hk : k < σ.length
    · exact h k hk
    · unfold bdryB; simp; omega
  · intro h k _; exact h k

variable {t : ℕ → Ty} {ℓ : ℕ → ℕ}

/-! ### First and last occurrences of blocks -/

/-- The last entry of a block. -/
def lastOf (b : List Occ) : Occ := b.getLastD (0, 0, false)

/-- The first entry of a block. -/
def headOf (b : List Occ) : Occ := b.headD (0, 0, false)

theorem getLast?_eq_lastOf {b : List Occ} (hb : b ≠ []) : b.getLast? = some (lastOf b) := by
  unfold lastOf; rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hb]; rfl

theorem head?_eq_headOf {b : List Occ} (hb : b ≠ []) : b.head? = some (headOf b) := by
  cases b with
  | nil => exact absurd rfl hb
  | cons a b => rfl

theorem lastOf_blk {c : ℕ} {s : Bool} (h : 1 ≤ ℓ c) :
    lastOf (blk t ℓ c s) = (c, if s = true ∧ t c = .N then 0 else ℓ c - 1, s) := by
  obtain ⟨n, hn⟩ : ∃ n, ℓ c = n + 1 := ⟨ℓ c - 1, by omega⟩
  unfold lastOf blk fwd
  split_ifs
  · rw [List.getLastD_eq_getLast?, List.getLast?_reverse, hn, List.range_succ_eq_map]; simp
  · rw [List.getLastD_eq_getLast?, hn, List.getLast?_map, List.getLast?_range]; simp

theorem headOf_blk {c : ℕ} {s : Bool} (h : 1 ≤ ℓ c) :
    headOf (blk t ℓ c s) = (c, if s = true ∧ t c = .N then ℓ c - 1 else 0, s) := by
  obtain ⟨n, hn⟩ : ∃ n, ℓ c = n + 1 := ⟨ℓ c - 1, by omega⟩
  unfold headOf blk fwd
  split_ifs
  · rw [List.headD_eq_head?, List.head?_reverse, hn, List.getLast?_map, List.getLast?_range]
    simp
  · rw [List.headD_eq_head?, hn, List.range_succ_eq_map]; simp

/-- The boundary pair `(last of block k, first of block k + 1)`. -/
def seam (t : ℕ → Ty) (ℓ : ℕ → ℕ) (σ : List ℕ) (k : ℕ) : Occ × Occ :=
  (lastOf ((blocks t ℓ [] σ).getD k []), headOf ((blocks t ℓ [] σ).getD (k + 1) []))

theorem lastOf_blocks {σ : List ℕ} (hadm : Adm t ℓ σ) {m : ℕ} (hm : m < σ.length) :
    lastOf ((blocks t ℓ [] σ).getD m []) = (σ[m], if flagAt σ m hm = true ∧ t σ[m] = .N then 0
      else ℓ σ[m] - 1, flagAt σ m hm) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hm), getElem_blocks_nil]
  exact lastOf_blk (hadm.pos (List.getElem_mem _))

theorem headOf_blocks {σ : List ℕ} (hadm : Adm t ℓ σ) {m : ℕ} (hm : m < σ.length) :
    headOf ((blocks t ℓ [] σ).getD m []) = (σ[m], if flagAt σ m hm = true ∧ t σ[m] = .N then
      ℓ σ[m] - 1 else 0, flagAt σ m hm) := by
  rw [List.getD_eq_getElem _ _ (by simpa using hm), getElem_blocks_nil]
  exact headOf_blk (hadm.pos (List.getElem_mem _))

/-- Adjacent occurrences of the expansion: inside a block, or across a block boundary. -/
theorem adj_occ {σ : List ℕ} (hadm : Adm t ℓ σ) {x y : Occ} :
    Adj (occ t ℓ σ) x y ↔ (∃ k, ∃ hk : k < σ.length, Adj ((blocks t ℓ [] σ)[k]'(by simpa)) x y) ∨
      ∃ k, k + 1 < σ.length ∧ seam t ℓ σ k = (x, y) := by
  unfold occ
  rw [adj_flatten (blocks_ne_nil hadm)]
  apply or_congr
  · constructor
    · rintro ⟨b, hb, h⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb
      exact ⟨k, by simpa using hk, h⟩
    · rintro ⟨k, hk, h⟩
      exact ⟨_, List.getElem_mem _, h⟩
  · have bk : ∀ j (hj : j < σ.length), (blocks t ℓ [] σ)[j]'(by simpa using hj) ≠ [] :=
      fun j hj => blocks_ne_nil hadm _ (List.getElem_mem _)
    constructor
    · rintro ⟨k, hk, h1, h2⟩
      simp only [length_blocks] at hk
      refine ⟨k, hk, ?_⟩
      rw [getLast?_eq_lastOf (bk k (by omega))] at h1
      rw [head?_eq_headOf (bk (k + 1) hk)] at h2
      simp only [Option.some.injEq] at h1 h2
      simp only [seam, Prod.mk.injEq]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      exact ⟨h1, h2⟩
    · rintro ⟨k, hk, h⟩
      simp only [seam, Prod.mk.injEq] at h
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
        at h
      refine ⟨k, by simpa using hk, ?_, ?_⟩
      · rw [getLast?_eq_lastOf (bk k (by omega)), h.1]
      · rw [head?_eq_headOf (bk (k + 1) hk), h.2]

/-! ### Index arithmetic for the ends of blocks -/

theorem ne_N_of_last_last {c : ℕ} (hℓ : t c ≠ .one → 2 ≤ ℓ c) {s : Bool}
    (h : (if s = true ∧ t c = .N then 0 else ℓ c - 1) =
      (if (!s) = true ∧ t c = .N then 0 else ℓ c - 1)) : t c ≠ .N := by
  intro hN
  have := hℓ (by rw [hN]; decide)
  cases s <;> simp [hN] at h <;> omega

theorem ne_N_of_head_head {c : ℕ} (hℓ : t c ≠ .one → 2 ≤ ℓ c) {s : Bool}
    (h : (if s = true ∧ t c = .N then ℓ c - 1 else 0) =
      (if (!s) = true ∧ t c = .N then ℓ c - 1 else 0)) : t c ≠ .N := by
  intro hN
  have := hℓ (by rw [hN]; decide)
  cases s <;> simp [hN] at h <;> omega

theorem ne_P_of_last_head {c : ℕ} (hℓ : t c ≠ .one → 2 ≤ ℓ c) {s : Bool}
    (h : (if s = true ∧ t c = .N then 0 else ℓ c - 1) =
      (if (!s) = true ∧ t c = .N then ℓ c - 1 else 0)) : t c ≠ .P := by
  intro hP
  have := hℓ (by rw [hP]; decide)
  cases s <;> simp [hP] at h <;> omega

/-! ### A link across a boundary forces `bdryB` -/

theorem flagAt_ne_of_eq {σ : List ℕ} (hσ : IsDOW σ) {i j : ℕ} (hi : i < σ.length)
    (hj : j < σ.length) (e : σ[i] = σ[j]) (hij : i ≠ j) : flagAt σ i hi ≠ flagAt σ j hj := by
  intro hf
  apply hij
  refine hσ.pos_eq hi hj e ?_
  simp only [flagAt, decide_eq_decide] at hf
  exact hf

/-- **A link across the boundary `k` forces `bdryB σ t k`.** -/
theorem bdryB_of_olink {σ : List ℕ} (hσ : IsDOW σ) (hadm : Adm t ℓ σ) {k : ℕ}
    (hk : k + 1 < σ.length) (h : OLink (occ t ℓ σ) (seam t ℓ σ k).1 (seam t ℓ σ k).2) :
    bdryB σ t k = true := by
  have hk0 : k < σ.length := by omega
  obtain ⟨-, hsym, hoth⟩ := h
  have hℓ : ∀ c ∈ σ, t c ≠ .one → 2 ≤ ℓ c := fun c hc => (hadm c hc).2
  have pe : ∀ i j (hi : i < σ.length) (hj : j < σ.length), σ[i] = σ[j] →
      flagAt σ i hi = flagAt σ j hj → i = j :=
    fun i j hi hj e f => hσ.pos_eq hi hj e (by simpa [flagAt] using f)
  simp only [seam, lastOf_blocks hadm hk0, headOf_blocks hadm hk] at hsym hoth
  generalize hfk : flagAt σ k hk0 = fk at hsym hoth
  generalize hfk1 : flagAt σ (k + 1) hk = fk1 at hsym hoth
  have mk : σ[k] ∈ σ := List.getElem_mem _
  have mk1 : σ[k + 1] ∈ σ := List.getElem_mem _
  rw [bdryB_iff hk]
  rcases hoth with h' | h'
  · rcases (adj_occ hadm).1 h' with ⟨i, hi, hb⟩ | ⟨m, hm, hs⟩
    · have m1 := (mem_blocks_getElem _).1 hb.mem_left
      have m2 := (mem_blocks_getElem _).1 hb.mem_right
      simp only [Occ.oth] at m1 m2
      exfalso
      have := pe k (k + 1) hk0 hk (m1.1.trans m2.1.symm) (by
        rw [hfk, hfk1]
        have := m1.2.2.trans m2.2.2.symm
        cases fk <;> cases fk1 <;> simp_all)
      omega
    · have hm0 : m < σ.length := by omega
      simp only [seam, Prod.mk.injEq, lastOf_blocks hadm hm0, headOf_blocks hadm hm, Occ.oth]
        at hs
      generalize hfm : flagAt σ m hm0 = fm at hs
      generalize hfm1 : flagAt σ (m + 1) hm = fm1 at hs
      obtain ⟨⟨e1, e2, e3⟩, ⟨e4, e5, e6⟩⟩ := hs
      subst e3 e6
      rw [e1] at e2
      rw [e4] at e5
      have hcN := ne_N_of_last_last (hℓ _ mk) (s := fk) e2.symm
      have hdN := ne_N_of_head_head (hℓ _ mk1) (s := fk1) e5.symm
      have hmk : m ≠ k := by
        rintro rfl
        rw [hfk] at hfm
        cases fk <;> simp at hfm
      have hcd : σ[k] ≠ σ[k + 1] := by
        intro hcd
        have f01 : fk ≠ fk1 := fun e => by
          have := pe k (k + 1) hk0 hk hcd (by rw [hfk, hfk1, e])
          omega
        have h1 : m = k + 1 := pe m (k + 1) hm0 hk (e1.trans hcd) (by
          rw [hfm, hfk1]; cases fk <;> cases fk1 <;> simp_all)
        have h2 : m + 1 = k := pe (m + 1) k hm hk0 (e4.trans hcd.symm) (by
          rw [hfm1, hfk]; cases fk <;> cases fk1 <;> simp_all)
        omega
      exact ⟨hcd, Or.inl ⟨hcN, hdN, m, hm, hmk, e1, e4⟩⟩
  · rcases (adj_occ hadm).1 h' with ⟨i, hi, hb⟩ | ⟨m, hm, hs⟩
    · have m1 := (mem_blocks_getElem _).1 hb.mem_left
      have m2 := (mem_blocks_getElem _).1 hb.mem_right
      simp only [Occ.oth] at m1 m2
      exfalso
      have := pe k (k + 1) hk0 hk (m2.1.trans m1.1.symm) (by
        rw [hfk, hfk1]
        have := m1.2.2.trans m2.2.2.symm
        cases fk <;> cases fk1 <;> simp_all)
      omega
    · have hm0 : m < σ.length := by omega
      simp only [seam, Prod.mk.injEq, lastOf_blocks hadm hm0, headOf_blocks hadm hm, Occ.oth]
        at hs
      generalize hfm : flagAt σ m hm0 = fm at hs
      generalize hfm1 : flagAt σ (m + 1) hm = fm1 at hs
      obtain ⟨⟨e1, e2, e3⟩, ⟨e4, e5, e6⟩⟩ := hs
      subst e3 e6
      rw [e1] at e2
      rw [e4] at e5
      have hdP := ne_P_of_last_head (hℓ _ mk1) (s := !fk1) (by rw [e2, Bool.not_not])
      have hcP := ne_P_of_last_head (hℓ _ mk) (s := fk) e5.symm
      have hmk1 : m ≠ k + 1 := by
        rintro rfl
        rw [hfk1] at hfm
        cases fk1 <;> simp at hfm
      have hmk : m + 1 ≠ k := by
        rintro rfl
        rw [hfk] at hfm1
        cases fk <;> simp at hfm1
      have hcd : σ[k] ≠ σ[k + 1] := by
        intro hcd
        have f01 : fk ≠ fk1 := fun e => by
          have := pe k (k + 1) hk0 hk hcd (by rw [hfk, hfk1, e])
          omega
        have h1 : m = k := pe m k hm0 hk0 (e1.trans hcd.symm) (by
          rw [hfm, hfk]; revert f01; cases fk <;> cases fk1 <;> decide)
        subst h1
        apply hsym
        simp only [Occ.sym, Prod.mk.injEq]
        refine ⟨hcd, ?_⟩
        have hf : fk = !fk1 := hfk.symm.trans hfm
        rw [hf, hcd]
        exact e2
      exact ⟨hcd, Or.inr ⟨hcP, hdP, m, hm, hmk1, hmk, e1, e4⟩⟩

end DOW
