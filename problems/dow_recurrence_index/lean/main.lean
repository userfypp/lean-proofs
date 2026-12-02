module

public import problems.dow_recurrence_index.lean.enum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The number of leximin DOWs of index two

Every DOW is the expansion of a valid typed skeleton (`norm` of the skeleton with one chord per
symbol), unique once the skeleton is canonical (`skeleton_unique`). The index-two DOWs of size
`n` therefore correspond to the triples `(σ, t, ℓ)` with `(σ, t)` in the enumerated list
`famsAll` and `ℓ` an admissible length vector with sum `n`. Counting the length vectors gives
`a(n) = (7n³ - 18n² - 7n + 30) / 3` for `n ≥ 3`, which is Conjecture 6.1.
-/

@[expose] public section

namespace DOW

variable {t : ℕ → Ty} {ℓ : ℕ → ℕ}

/-! ### Renaming labels -/

theorem blk_map {f : ℕ → ℕ} {t' : ℕ → Ty} {ℓ' : ℕ → ℕ} {c : ℕ} (ht : t' (f c) = t c)
    (hl : ℓ' (f c) = ℓ c) (s : Bool) :
    blk t' ℓ' (f c) s = (blk t ℓ c s).map (fun o => (f o.1, o.2)) := by
  unfold blk fwd
  rw [ht, hl]
  split_ifs <;> simp [List.map_reverse, Function.comp_def]

theorem blocks_map {f : ℕ → ℕ} {t' : ℕ → Ty} {ℓ' : ℕ → ℕ} :
    ∀ (σ seen : List ℕ), Set.InjOn f {c | c ∈ seen ∨ c ∈ σ} →
    (∀ c ∈ σ, t' (f c) = t c) → (∀ c ∈ σ, ℓ' (f c) = ℓ c) →
    blocks t' ℓ' (seen.map f) (σ.map f) =
      (blocks t ℓ seen σ).map (List.map (fun o => (f o.1, o.2)))
  | [], _, _, _, _ => rfl
  | c :: σ, seen, hf, ht, hl => by
    simp only [List.map_cons, blocks_cons]
    have hm : decide (f c ∈ seen.map f) = decide (c ∈ seen) := by
      apply decide_eq_decide.2
      constructor
      · intro h
        obtain ⟨a, ha, e⟩ := List.mem_map.1 h
        rw [hf (Or.inl ha) (Or.inr (by simp)) e] at ha; exact ha
      · exact List.mem_map_of_mem
    rw [hm, blk_map (ht c (by simp)) (hl c (by simp))]
    congr 1
    rw [← List.map_cons]
    exact blocks_map σ (c :: seen)
      (fun a ha b hb e => hf (by simp at ha ⊢; tauto) (by simp at hb ⊢; tauto) e)
      (fun a ha => ht a (by simp [ha])) (fun a ha => hl a (by simp [ha]))

theorem expand_map {f : ℕ → ℕ} {t' : ℕ → Ty} {ℓ' : ℕ → ℕ} {σ : List ℕ}
    (hf : Set.InjOn f {c | c ∈ σ}) (ht : ∀ c ∈ σ, t' (f c) = t c)
    (hl : ∀ c ∈ σ, ℓ' (f c) = ℓ c) :
    expand t' ℓ' (σ.map f) = (expand t ℓ σ).map (fun p => (f p.1, p.2)) := by
  unfold expand occ
  rw [← List.map_nil (f := f), blocks_map σ [] (by simpa using hf) ht hl, ← List.map_flatten,
    List.map_map, List.map_map]
  rfl

theorem expand_congr {t' : ℕ → Ty} {ℓ' : ℕ → ℕ} {σ : List ℕ}
    (ht : ∀ c ∈ σ, t c = t' c) (hl : ∀ c ∈ σ, ℓ c = ℓ' c) : expand t ℓ σ = expand t' ℓ' σ := by
  have := expand_map (f := id) (t := t) (ℓ := ℓ) (t' := t') (ℓ' := ℓ') (σ := σ)
    (fun _ _ _ _ e => e) (fun c hc => (ht c hc).symm) (fun c hc => (hl c hc).symm)
  simpa using this.symm

theorem bdryB_map {f : ℕ → ℕ} {t' : ℕ → Ty} {σ : List ℕ} (hf : Set.InjOn f {c | c ∈ σ})
    (ht : ∀ c ∈ σ, t' (f c) = t c) (k : ℕ) : bdryB (σ.map f) t' k = bdryB σ t k := by
  by_cases hk : k + 1 < σ.length
  · have e : ∀ a b (ha : a < σ.length) (hb : b < σ.length), f σ[a] = f σ[b] ↔ σ[a] = σ[b] :=
      fun a b ha hb => ⟨fun h => hf (List.getElem_mem _) (List.getElem_mem _) h,
        fun h => by rw [h]⟩
    have e' : ∀ a (ha : a < σ.length), t' (f σ[a]) = t σ[a] := fun a ha => ht _ (List.getElem_mem _)
    rw [Bool.eq_iff_iff, bdryB_iff (by simpa using hk), bdryB_iff hk]
    simp only [List.getElem_map, List.length_map, e', ne_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => h1 (by rw [h]), ?_⟩
      rcases h2 with ⟨a, b, m, hm, c1, c2, c3⟩ | ⟨a, b, m, hm, c1, c2, c3, c4⟩
      · exact Or.inl ⟨a, b, m, hm, c1, (e _ _ _ _).1 c2, (e _ _ _ _).1 c3⟩
      · exact Or.inr ⟨a, b, m, hm, c1, c2, (e _ _ _ _).1 c3, (e _ _ _ _).1 c4⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun h => h1 ((e _ _ _ _).1 h), ?_⟩
      rcases h2 with ⟨a, b, m, hm, c1, c2, c3⟩ | ⟨a, b, m, hm, c1, c2, c3, c4⟩
      · exact Or.inl ⟨a, b, m, hm, c1, by rw [c2], by rw [c3]⟩
      · exact Or.inr ⟨a, b, m, hm, c1, c2, by rw [c3], by rw [c4]⟩
  · have h0 : ∀ (τ : List ℕ) (u : ℕ → Ty), ¬ k + 1 < τ.length → bdryB τ u k = false := by
      intro τ u h; unfold bdryB; simp [h]
    rw [h0 _ _ (by simpa using hk), h0 _ _ hk]

theorem validB_map {f : ℕ → ℕ} {t' : ℕ → Ty} {σ : List ℕ} (hf : Set.InjOn f {c | c ∈ σ})
    (ht : ∀ c ∈ σ, t' (f c) = t c) : validB (σ.map f) t' = validB σ t := by
  rw [Bool.eq_iff_iff, validB_iff, validB_iff]
  simp only [bdryB_map hf ht]

/-! ### Sizes and labels -/

theorem size_expand {σ : List ℕ} (hσ : IsDOW σ) :
    size (expand t ℓ σ) = ∑ c ∈ σ.toFinset, ℓ c := by
  unfold size
  have : (expand t ℓ σ).toFinset =
      σ.toFinset.biUnion (fun c => (Finset.range (ℓ c)).image (fun j => (c, j))) := by
    ext p
    simp only [List.mem_toFinset, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hp
      have := mem_expand hσ hp
      exact ⟨p.1, this.1, p.2, this.2, rfl⟩
    · rintro ⟨c, hc, j, hj, rfl⟩
      exact mem_expand_of hσ hc hj
  rw [this, Finset.card_biUnion]
  · congr 1; ext c
    rw [Finset.card_image_of_injective _ (fun a b e => by simpa using e), Finset.card_range]
  · intro a _ b _ hab
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨i, -, rfl⟩ := h1
    obtain ⟨j, -, e⟩ := h2
    exact hab (congrArg Prod.fst e).symm

theorem canonAux_toFinset : ∀ (σ : List ℕ) (m : ℕ), canonAux m σ = true →
    ∃ M, Finset.range m ∪ σ.toFinset = Finset.range M
  | [], m, _ => ⟨m, by simp⟩
  | x :: σ, m, h => by
    unfold canonAux at h
    split_ifs at h with h1 h2
    · obtain ⟨M, hM⟩ := canonAux_toFinset σ m h
      refine ⟨M, ?_⟩
      rw [← hM]; ext y
      simp only [Finset.mem_union, Finset.mem_range, List.toFinset_cons, Finset.mem_insert,
        List.mem_toFinset]
      constructor
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl h1
        · exact Or.inr h
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · subst h2
      obtain ⟨M, hM⟩ := canonAux_toFinset σ (x + 1) h
      refine ⟨M, ?_⟩
      rw [← hM]; ext y
      simp only [Finset.mem_union, Finset.mem_range, List.toFinset_cons, Finset.mem_insert,
        List.mem_toFinset]
      constructor
      · rintro (h | rfl | h)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr h
      · rintro (h | h)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

theorem IsCanon.toFinset {σ : List ℕ} (h : IsCanon σ) :
    σ.toFinset = Finset.range σ.toFinset.card := by
  obtain ⟨M, hM⟩ := canonAux_toFinset σ 0 h
  simp only [Finset.range_zero, Finset.empty_union] at hM
  rw [hM, Finset.card_range]

theorem IsDOW.length_eq {σ : List ℕ} (h : IsDOW σ) : σ.length = 2 * σ.toFinset.card := by
  rw [← List.sum_toFinset_count_eq_length, Finset.sum_congr rfl (fun a ha =>
    h a (List.mem_toFinset.1 ha))]
  simp [mul_comm]

/-- In a canonical DOW of length `2r`, the labels are `0, …, r - 1`. -/
theorem mem_iff_lt {σ : List ℕ} (hc : IsCanon σ) (hσ : IsDOW σ) {r : ℕ}
    (hr : σ.length = 2 * r) (c : ℕ) : c ∈ σ ↔ c < r := by
  have h1 := hc.toFinset
  have h2 := hσ.length_eq
  have : σ.toFinset.card = r := by omega
  rw [this] at h1
  rw [← List.mem_toFinset, h1, Finset.mem_range]

theorem expand_trivial (σ : List ℕ) :
    expand (fun _ => Ty.one) (fun _ => 1) σ = σ.map (fun c => (c, 0)) := by
  have : ∀ seen, ((blocks (fun _ => Ty.one) (fun _ => 1) seen σ).flatten).map Occ.sym =
      σ.map (fun c => (c, 0)) := by
    induction σ with
    | nil => intro; rfl
    | cons c σ ih =>
      intro seen
      simp only [blocks_cons, List.flatten_cons, List.map_append, ih, List.map_cons]
      simp [blk, fwd, Occ.sym]
  exact this []

theorem sum_range_getD : ∀ l : List ℕ, ∑ c ∈ Finset.range l.length, l.getD c 0 = l.sum
  | [] => rfl
  | a :: l => by
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, ← sum_range_getD l]
    simp [add_comm]

/-! ### The parametrization -/

/-- The length of label `c` given by a list. -/
def lfun (l : List ℕ) : ℕ → ℕ := fun c => l.getD c 0

/-- The leximin word of a triple `(σ, types, lengths)`. -/
def wordOf (q : List ℕ × List Ty × List ℕ) : List ℕ+ :=
  (canonize (expand (tfun q.2.1) (lfun q.2.2) q.1)).map Nat.succPNat

/-- The triples of size `n`: an enumerated skeleton and an admissible length vector. -/
@[irreducible] def T (n : ℕ) : Finset (List ℕ × List Ty × List ℕ) :=
  famsAll.toFinset.biUnion (fun p => (Comp p.2 n).image (fun l => (p.1, p.2, l)))

theorem mem_T {n : ℕ} {σ : List ℕ} {tl : List Ty} {l : List ℕ} :
    (σ, tl, l) ∈ T n ↔ (σ, tl) ∈ famsAll ∧ l ∈ Comp tl n := by
  simp only [T, Finset.mem_biUnion, List.mem_toFinset, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨σ', tl'⟩, hp, l', hl', rfl, rfl, rfl⟩; exact ⟨hp, hl'⟩
  · rintro ⟨hp, hl⟩; exact ⟨(σ, tl), hp, l, hl, rfl, rfl, rfl⟩

theorem mem_famsAll {σ : List ℕ} {tl : List Ty} :
    (σ, tl) ∈ famsAll ↔ ∃ r, 2 ≤ r ∧ r ≤ 4 ∧ (σ, tl) ∈ fams r := by
  simp only [famsAll, List.mem_append]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨2, by omega, by omega, h⟩
    · exact ⟨3, by omega, by omega, h⟩
    · exact ⟨4, by omega, by omega, h⟩
  · rintro ⟨r, h1, h2, h⟩
    interval_cases r <;> simp [h]

theorem okLen_iff {ty : Ty} {a : ℕ} :
    okLen ty a ↔ (ty = .one → a = 1) ∧ (ty ≠ .one → 2 ≤ a) := by
  unfold okLen; split_ifs with h <;> simp [h]

theorem T_facts {n : ℕ} {σ : List ℕ} {tl : List Ty} {l : List ℕ} (hq : (σ, tl, l) ∈ T n) :
    IsDOW σ ∧ IsCanon σ ∧ σ.length = 2 * tl.length ∧ 2 ≤ tl.length ∧
      Adm (tfun tl) (lfun l) σ ∧ validB σ (tfun tl) = true ∧ pi2B σ (tfun tl) = true ∧
      l.length = tl.length ∧ l.sum = n := by
  obtain ⟨hp, hl⟩ := mem_T.1 hq
  obtain ⟨r, hr2, -, hf⟩ := mem_famsAll.1 hp
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (mem_fams r σ tl).1 hf
  obtain ⟨hF, hs⟩ := (mem_Comp tl n l).1 hl
  have hlen := hF.length_eq
  refine ⟨h3, h2, by omega, by omega, ?_, h5, h6, hlen.symm, hs⟩
  intro c hc
  have hcr : c < tl.length := (mem_iff_lt h2 h3 (by omega) c).1 hc
  have e1 : tfun tl c = tl[c] := List.getD_eq_getElem _ _ hcr
  have e2 : lfun l c = l[c]'(by omega) := List.getD_eq_getElem _ _ (by omega)
  rw [e1, e2]
  exact okLen_iff.1 ((List.forall₂_iff_get.1 hF).2 c hcr (by omega))

theorem canonize_facts {α : Type*} [DecidableEq α] (W : List α) :
    patternIndex (canonize W) = patternIndex W ∧ size (canonize W) = size W := by
  obtain ⟨h, hh, e⟩ := canonize_eq_map W
  rw [e]; exact ⟨patternIndex_map hh, size_map_injOn hh⟩

/-- Every triple gives a leximin DOW of size `n` and index two. -/
theorem wordOf_mem {n : ℕ} {σ : List ℕ} {tl : List Ty} {l : List ℕ} (hq : (σ, tl, l) ∈ T n) :
    wordOf (σ, tl, l) ∈ leximinOfIndex n 2 := by
  obtain ⟨hσ, hcan, hlen, hr, hadm, hval, hpi, hll, hsum⟩ := T_facts hq
  have hne : σ ≠ [] := by
    intro h; have := congrArg List.length h; simp only [List.length_nil] at this; omega
  have hpi2 : patternIndex (expand (tfun tl) (lfun l) σ) = 2 := (pi2B_iff hσ hadm hval hne).2 hpi
  have hW : wordOf (σ, tl, l) = (canonize (expand (tfun tl) (lfun l) σ)).map Nat.succPNat := rfl
  have hinj : Set.InjOn Nat.succPNat {x | x ∈ canonize (expand (tfun tl) (lfun l) σ)} :=
    fun a _ b _ e => Nat.succPNat_injective e
  obtain ⟨hpc, hsc⟩ := canonize_facts (expand (tfun tl) (lfun l) σ)
  refine ⟨?_, ?_, ?_⟩
  · rw [isLeximin_iff, hW]
    refine ⟨?_, ?_⟩
    · obtain ⟨h, hh, e⟩ := canonize_eq_map (expand (tfun tl) (lfun l) σ)
      have hd : IsDOW (canonize (expand (tfun tl) (lfun l) σ)) := by
        rw [e]; exact hσ.expand.map_injOn hh
      exact hd.map_injOn hinj
    · rw [List.map_map]
      have : (PNat.natPred ∘ Nat.succPNat) = id := funext Nat.natPred_succPNat
      rw [this, List.map_id]; exact isCanon_canonize _
  · rw [hW, size_map_injOn hinj, hsc, size_expand hσ]
    have hT : σ.toFinset = Finset.range l.length := by
      rw [hcan.toFinset]; congr 1; have := hσ.length_eq; omega
    rw [hT, ← hsum, ← sum_range_getD]
    rfl
  · rw [hW, patternIndex_map hinj, hpc, hpi2]

theorem expand_nil : expand t ℓ [] = [] := rfl

/-- Every leximin DOW of size `n ≥ 3` and index two comes from a triple. -/
theorem exists_of_mem {n : ℕ} (hn : 3 ≤ n) {w : List ℕ+} (hw : w ∈ leximinOfIndex n 2) :
    ∃ q ∈ T n, wordOf q = w := by
  obtain ⟨hlex, hsize, hpi⟩ := hw
  obtain ⟨hwd, hwc⟩ := (isLeximin_iff w).1 hlex
  have hnp : Set.InjOn PNat.natPred {x | x ∈ w} := fun a _ b _ e => PNat.natPred_injective e
  have hσ₀ : IsDOW (w.map PNat.natPred) := hwd.map_injOn hnp
  have hadm₀ : Adm (fun _ => Ty.one) (fun _ => 1) (w.map PNat.natPred) :=
    fun c _ => ⟨fun _ => rfl, fun h => absurd rfl h⟩
  obtain ⟨ℓ₁, g, hσ₁, hadm₁, hval₁, hg, hE₁⟩ := norm_spec hσ₀ hadm₀
  generalize (norm (w.map PNat.natPred) (fun _ => Ty.one)).1 = σ₁ at hσ₁ hadm₁ hval₁ hE₁
  generalize (norm (w.map PNat.natPred) (fun _ => Ty.one)).2 = t₁ at hσ₁ hadm₁ hval₁ hE₁
  have hc₁ : canonize (expand t₁ ℓ₁ σ₁) = w.map PNat.natPred := by
    rw [hE₁, canonize_map hg, expand_trivial,
      canonize_map (fun a _ b _ e => by simpa using e), hwc.canonize_eq]
  -- relabel `σ₁` canonically
  obtain ⟨hs, hsinj, hsc⟩ := canonize_eq_map σ₁
  have hinv : ∀ c ∈ σ₁, Function.invFunOn hs {c | c ∈ σ₁} (hs c) = c :=
    fun c hc => hsinj.leftInvOn_invFunOn hc
  have ht₂ : ∀ c ∈ σ₁, (t₁ ∘ Function.invFunOn hs {c | c ∈ σ₁}) (hs c) = t₁ c :=
    fun c hc => by simp [hinv c hc]
  have hl₂ : ∀ c ∈ σ₁, (ℓ₁ ∘ Function.invFunOn hs {c | c ∈ σ₁}) (hs c) = ℓ₁ c :=
    fun c hc => by simp [hinv c hc]
  generalize t₁ ∘ Function.invFunOn hs {c | c ∈ σ₁} = t₂ at ht₂
  generalize ℓ₁ ∘ Function.invFunOn hs {c | c ∈ σ₁} = ℓ₂ at hl₂
  have hE₂ := expand_map hsinj ht₂ hl₂
  have hrel : Set.InjOn (fun p : ℕ × ℕ => (hs p.1, p.2)) {p | p ∈ expand t₁ ℓ₁ σ₁} := by
    intro p hp q hq e
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (hsinj (mem_expand hσ₁ hp).1 (mem_expand hσ₁ hq).1 e.1) e.2
  have hσ₂ : IsDOW (σ₁.map hs) := hσ₁.map_injOn hsinj
  have hcan₂ : IsCanon (σ₁.map hs) := by rw [← hsc]; exact isCanon_canonize σ₁
  have hc₂ : canonize (expand t₂ ℓ₂ (σ₁.map hs)) = w.map PNat.natPred := by
    rw [hE₂, canonize_map hrel, hc₁]
  have hadm₂ : Adm t₂ ℓ₂ (σ₁.map hs) := by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    rw [ht₂ c' hc', hl₂ c' hc']; exact hadm₁ c' hc'
  have hval₂ : validB (σ₁.map hs) t₂ = true := by rw [validB_map hsinj ht₂]; exact hval₁
  generalize σ₁.map hs = σ₂ at hσ₂ hcan₂ hc₂ hE₂ hadm₂ hval₂
  have hpi₂ : patternIndex (expand t₂ ℓ₂ σ₂) = 2 := by
    rw [← (canonize_facts _).1, hc₂, patternIndex_map hnp, hpi]
  have hsz₂ : size (expand t₂ ℓ₂ σ₂) = n := by
    rw [← (canonize_facts _).2, hc₂, size_map_injOn hnp, hsize]
  have hne₂ : σ₂ ≠ [] := by
    intro h; rw [h, expand_nil] at hsz₂; simp [size] at hsz₂; omega
  obtain ⟨h3, c, hc, hsc'⟩ := (pi2_iff hσ₂ hadm₂ hval₂ hne₂).1 hpi₂
  have h8 := length_le_eight hσ₂ hadm₂ hval₂ hc hsc'
  obtain ⟨r, hr⟩ : ∃ r, σ₂.toFinset.card = r := ⟨_, rfl⟩
  have hlenr : σ₂.length = 2 * r := by rw [← hr]; exact hσ₂.length_eq
  have hT : σ₂.toFinset = Finset.range r := by rw [hcan₂.toFinset, hr]
  have hlt : ∀ c, c ∈ σ₂ ↔ c < r := mem_iff_lt hcan₂ hσ₂ hlenr
  have htf : ∀ c ∈ σ₂, tfun ((List.range r).map t₂) c = t₂ c := fun c hc => by
    have := (hlt c).1 hc
    rw [tfun, List.getD_eq_getElem _ _ (by simpa using this)]; simp
  have hlf : ∀ c ∈ σ₂, lfun ((List.range r).map ℓ₂) c = ℓ₂ c := fun c hc => by
    have := (hlt c).1 hc
    rw [lfun, List.getD_eq_getElem _ _ (by simpa using this)]; simp
  have hEq : expand (tfun ((List.range r).map t₂)) (lfun ((List.range r).map ℓ₂)) σ₂ =
      expand t₂ ℓ₂ σ₂ := expand_congr htf hlf
  have hadm' : Adm (tfun ((List.range r).map t₂)) (lfun ((List.range r).map ℓ₂)) σ₂ :=
    fun c hc => by rw [htf c hc, hlf c hc]; exact hadm₂ c hc
  have hval' : validB σ₂ (tfun ((List.range r).map t₂)) = true := by
    have := validB_map (f := id) (t := t₂) (t' := tfun ((List.range r).map t₂)) (σ := σ₂)
      (fun _ _ _ _ e => e) htf
    rw [List.map_id] at this
    rw [this]; exact hval₂
  refine ⟨(σ₂, (List.range r).map t₂, (List.range r).map ℓ₂), mem_T.2 ⟨mem_famsAll.2
    ⟨r, by omega, by omega, (mem_fams r σ₂ _).2 ⟨hlenr, hcan₂, hσ₂, by simp, hval', ?_⟩⟩,
    (mem_Comp _ n _).2 ⟨?_, ?_⟩⟩, ?_⟩
  · exact (pi2B_iff hσ₂ hadm' hval' hne₂).1 (by rw [hEq]; exact hpi₂)
  · rw [List.forall₂_iff_get]
    refine ⟨by simp, fun i h1 h2 => ?_⟩
    have hi : i < r := by simpa using h1
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range]
    exact okLen_iff.2 (hadm₂ i ((hlt i).2 hi))
  · have e := sum_range_getD ((List.range r).map ℓ₂)
    rw [List.length_map, List.length_range] at e
    rw [← e, ← hsz₂, size_expand hσ₂, hT]
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.mem_range] at hc
    rw [List.getD_eq_getElem _ _ (by simpa using hc)]; simp
  · show (canonize (expand (tfun ((List.range r).map t₂)) (lfun ((List.range r).map ℓ₂)) σ₂)).map
      Nat.succPNat = w
    rw [hEq, hc₂, List.map_map]
    have : (Nat.succPNat ∘ PNat.natPred) = id := funext PNat.succPNat_natPred
    rw [this, List.map_id]

/-- Different triples give different words. -/
theorem wordOf_injOn (n : ℕ) : Set.InjOn wordOf ↑(T n) := by
  rintro ⟨σ, tl, l⟩ hq ⟨σ', tl', l'⟩ hq' e
  obtain ⟨hσ, hcan, hlen, -, hadm, hval, -, hll, -⟩ := T_facts (Finset.mem_coe.1 hq)
  obtain ⟨hσ', hcan', hlen', -, hadm', hval', -, hll', -⟩ := T_facts (Finset.mem_coe.1 hq')
  have e' : canonize (expand (tfun tl) (lfun l) σ) =
      canonize (expand (tfun tl') (lfun l') σ') :=
    (List.map_injective_iff.2 Nat.succPNat_injective) e
  obtain ⟨h, hh, eh⟩ := canonize_eq_map (expand (tfun tl) (lfun l) σ)
  obtain ⟨h', hh', eh'⟩ := canonize_eq_map (expand (tfun tl') (lfun l') σ')
  rw [eh, eh'] at e'
  obtain ⟨rfl, hc⟩ := skeleton_unique hσ hadm hval hcan hσ' hadm' hval' hcan' hh hh' e'
  have hmem : ∀ i, i < tl.length → i ∈ σ := fun i hi => (mem_iff_lt hcan hσ hlen i).2 hi
  have htl : tl = tl' := by
    apply List.ext_getElem (by omega)
    intro i h1 h2
    have := (hc i (hmem i h1)).1
    rwa [tfun, tfun, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  have hl : l = l' := by
    apply List.ext_getElem (by omega)
    intro i h1 h2
    have := (hc i (hmem i (by omega))).2
    rwa [lfun, lfun, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
  rw [htl, hl]

theorem card_T (n : ℕ) : (T n).card = (famsKeys.map (fun k => cf (k.1 - k.2) k.2 n)).sum := by
  unfold T
  rw [Finset.card_biUnion]
  · have hinj : ∀ p : List ℕ × List Ty, Function.Injective (fun l : List ℕ => (p.1, p.2, l)) :=
      fun p a b e => by simpa using e
    simp only [Finset.card_image_of_injective _ (hinj _)]
    rw [List.sum_toFinset _ famsAll_check.1]
    simp only [card_Comp]
    rw [← (famsAll_check.2.map (fun k => cf (k.1 - k.2) k.2 n)).sum_eq, List.map_map]
    rfl
  · intro p _ p' _ hpp
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨a, -, rfl⟩ := h1
    obtain ⟨b, -, e⟩ := h2
    simp only [Prod.mk.injEq] at e
    exact hpp (Prod.ext e.1.symm e.2.1.symm)

theorem famsKeys_formula (n : ℕ) (hn : 3 ≤ n) :
    3 * (famsKeys.map (fun k => cf (k.1 - k.2) k.2 n)).sum + 18 * n ^ 2 + 7 * n =
      7 * n ^ 3 + 30 := by
  simp only [famsKeys, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
    Nat.nsmul_eq_mul]
  by_cases h6 : n ≤ 6
  · interval_cases n <;> decide
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have c2 : ∀ k, 2 * k.choose 2 = k * (k - 1) := fun k => by
    have := Nat.descFactorial_eq_factorial_mul_choose k 2
    simp [Nat.descFactorial_succ, Nat.factorial] at this
    rw [← this]; ring
  have c3 : ∀ k, 6 * k.choose 3 = k * (k - 1) * (k - 2) := fun k => by
    have := Nat.descFactorial_eq_factorial_mul_choose k 3
    simp [Nat.descFactorial_succ, Nat.factorial] at this
    rw [← this]; ring
  have hA := c2 (m + 3)
  have hB := c3 (m + 2)
  have hC := c2 (m + 2)
  simp only [cf, show m + 3 - 1 = m + 2 by omega, show m + 2 - 1 = m + 1 by omega,
    show m + 2 - 2 = m by omega] at hA hB hC ⊢
  norm_num
  nlinarith [hA, hB, hC]

theorem leximinOfIndex_two_eq {n : ℕ} (hn : 3 ≤ n) : leximinOfIndex n 2 = wordOf '' ↑(T n) := by
  ext w
  constructor
  · intro hw
    obtain ⟨q, hq, rfl⟩ := exists_of_mem hn hw
    exact ⟨q, hq, rfl⟩
  · rintro ⟨⟨σ, tl, l⟩, hq, rfl⟩
    exact wordOf_mem hq

/-- **The number of leximin DOWs of size `n ≥ 3` with index two**, in `ℕ`:
`3 a(n) = 7n³ - 18n² - 7n + 30`. -/
theorem ncard_leximinOfIndex_two {n : ℕ} (hn : 3 ≤ n) :
    3 * (leximinOfIndex n 2).ncard + 18 * n ^ 2 + 7 * n = 7 * n ^ 3 + 30 := by
  rw [leximinOfIndex_two_eq hn, (wordOf_injOn n).ncard_image,
    Set.ncard_coe_finset, card_T]
  exact famsKeys_formula n hn

/-- **Conjecture 6.1** of arXiv:2612.00880 holds. -/
theorem conjecture61 : Conjecture61 := by
  intro n hn
  have h := ncard_leximinOfIndex_two hn
  have h' : ((3 * (leximinOfIndex n 2).ncard + 18 * n ^ 2 + 7 * n : ℕ) : ℚ) =
      ((7 * n ^ 3 + 30 : ℕ) : ℚ) := by rw [h]
  push_cast at h'
  linarith

end DOW
