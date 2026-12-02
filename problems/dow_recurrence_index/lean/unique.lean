module

public import problems.dow_recurrence_index.lean.merge
public import problems.dow_recurrence_index.lean.canon
public import problems.dow_recurrence_index.lean.fourchains

/-!
# The valid skeleton of a word is unique

In the expansion of a valid typed skeleton, two consecutive positions belong to the same block
exactly when their symbols are *linked* (`WLink`): the other occurrences of the two symbols are
adjacent too. Links are read off the word alone and survive renaming the symbols, so the word
determines its blocks (`splitAux`), hence the canonical skeleton, the lengths and the types.
-/

@[expose] public section

namespace DOW

variable {β γ : Type*} {t : ℕ → Ty} {ℓ : ℕ → ℕ}

theorem adj_iff_getElem {L : List β} {x y : β} :
    Adj L x y ↔ ∃ j, ∃ hj : j + 1 < L.length, L[j] = x ∧ L[j + 1] = y := by
  constructor
  · rintro ⟨l₁, l₂, rfl⟩
    refine ⟨l₁.length, by simp, ?_, ?_⟩
    · simp
    · rw [List.getElem_append_right (by simp)]; simp
  · rintro ⟨j, hj, rfl, rfl⟩
    refine ⟨L.take j, L.drop (j + 2), ?_⟩
    conv_lhs => rw [← List.take_append_drop j L]
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]

/-- Positions `i` and `i + 1` of `W` carry different symbols whose other occurrences are
adjacent: in the same order at `j`, or in the reverse order at `j`. -/
def WLink (W : List β) (i : ℕ) : Prop :=
  ∃ hi : i + 1 < W.length, W[i] ≠ W[i + 1] ∧ ∃ j, ∃ hj : j + 1 < W.length,
    (j ≠ i ∧ W[j] = W[i] ∧ W[j + 1] = W[i + 1]) ∨
      (j ≠ i + 1 ∧ j + 1 ≠ i ∧ W[j] = W[i + 1] ∧ W[j + 1] = W[i])

theorem wlink_map {g : β → γ} {W : List β} (hg : Set.InjOn g {x | x ∈ W}) (i : ℕ) :
    WLink (W.map g) i ↔ WLink W i := by
  have e : ∀ a b (ha : a < W.length) (hb : b < W.length), g W[a] = g W[b] ↔ W[a] = W[b] :=
    fun a b ha hb => ⟨fun h => hg (List.getElem_mem _) (List.getElem_mem _) h, fun h => h ▸ rfl⟩
  unfold WLink
  simp only [List.length_map, List.getElem_map]
  constructor
  · rintro ⟨hi, hne, j, hj, h⟩
    refine ⟨hi, fun h' => hne (by rw [h']), j, hj, ?_⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, (e _ _ _ _).1 h2, (e _ _ _ _).1 h3⟩
    · exact Or.inr ⟨h1, h2, (e _ _ _ _).1 h3, (e _ _ _ _).1 h4⟩
  · rintro ⟨hi, hne, j, hj, h⟩
    refine ⟨hi, fun h' => hne ((e _ _ _ _).1 h'), j, hj, ?_⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1, by rw [h2], by rw [h3]⟩
    · exact Or.inr ⟨h1, h2, by rw [h3], by rw [h4]⟩

/-- On an occurrence list, links of the word are the links `OLink` of occurrences. -/
theorem wlink_sym {O : List Occ} (hnd : O.Nodup) {i : ℕ} (hi : i + 1 < O.length) :
    WLink (O.map Occ.sym) i ↔ OLink O O[i] O[i + 1] := by
  have key : ∀ a b (ha : a < O.length) (hb : b < O.length), a ≠ b →
      (O[a].sym = O[b].sym ↔ O[a] = O[b].oth) := by
    intro a b ha hb hab
    constructor
    · intro h
      exact (Occ.eq_oth_of_sym h.symm (fun e => hab ((List.Nodup.getElem_inj_iff hnd).1
        e.symm))).trans rfl
    · intro h; rw [h, Occ.sym_oth]
  unfold WLink OLink
  simp only [List.length_map, List.getElem_map]
  constructor
  · rintro ⟨hi', hne, j, hj, h⟩
    refine ⟨adj_iff_getElem.2 ⟨i, hi, rfl, rfl⟩, hne, ?_⟩
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · left
      exact adj_iff_getElem.2 ⟨j, hj, (key _ _ _ _ h1).1 h2, (key _ _ _ _ (by omega)).1 h3⟩
    · right
      exact adj_iff_getElem.2 ⟨j, hj, (key _ _ _ _ h1).1 h3, (key _ _ _ _ h2).1 h4⟩
  · rintro ⟨-, hne, h⟩
    refine ⟨hi, hne, ?_⟩
    rcases h with h | h
    · obtain ⟨j, hj, e1, e2⟩ := adj_iff_getElem.1 h
      have hji : j ≠ i := by
        rintro rfl; exact Occ.oth_ne _ e1.symm
      exact ⟨j, hj, Or.inl ⟨hji, (key _ _ _ _ hji).2 e1, (key _ _ _ _ (by omega)).2 e2⟩⟩
    · obtain ⟨j, hj, e1, e2⟩ := adj_iff_getElem.1 h
      have h1 : j ≠ i + 1 := by
        rintro rfl; exact Occ.oth_ne _ e1.symm
      have h2 : j + 1 ≠ i := by
        intro e; subst e; exact Occ.oth_ne _ e2.symm
      exact ⟨j, hj, Or.inr ⟨h1, h2, (key _ _ _ _ h1).2 e1, (key _ _ _ _ h2).2 e2⟩⟩

/-- Adjacent occurrences inside a block are linked. -/
theorem olink_of_adj_blk {σ : List ℕ} (hσ : IsDOW σ) {c : ℕ} (hc : c ∈ σ) {s : Bool}
    {x y : Occ} (h : Adj (blk t ℓ c s) x y) : OLink (occ t ℓ σ) x y := by
  obtain ⟨σ₁, σ₂, σ₃, rfl, h1, h2, h3⟩ := hσ.split hc
  obtain ⟨X₁, X₂, X₃, hO, -⟩ := occ_split (t := t) (ℓ := ℓ) h1 h2 h3
  rw [hO]
  have hd : ∀ s', ∀ o ∈ blk t ℓ c s', o ∉ blk t ℓ c (!s') := by
    intro s' o ho ho'
    have := (mem_blk.1 ho).2.2.symm.trans (mem_blk.1 ho').2.2
    cases s' <;> simp at this
  have i1 : ∀ x y, Adj (blk t ℓ c false) x y →
      Adj (X₁ ++ blk t ℓ c false ++ X₂ ++ blk t ℓ c true ++ X₃) x y := fun x y h => by
    simpa [List.append_assoc] using h.infix X₁ (X₂ ++ blk t ℓ c true ++ X₃)
  have i2 : ∀ x y, Adj (blk t ℓ c true) x y →
      Adj (X₁ ++ blk t ℓ c false ++ X₂ ++ blk t ℓ c true ++ X₃) x y := fun x y h => by
    simpa [List.append_assoc] using h.infix (X₁ ++ blk t ℓ c false ++ X₂) X₃
  cases s
  · exact olink_twin (blk_nodup _ _) (hd false) (blk_true_sym c) i1 i2 h
  · have hd' : ∀ o ∈ blk t ℓ c true, o ∉ blk t ℓ c false := by simpa using hd true
    refine olink_twin (blk_nodup _ _) hd' ?_ i2 i1 h
    rcases blk_true_sym (t := t) (ℓ := ℓ) c with e | e
    · exact Or.inl e.symm
    · right; rw [e, List.reverse_reverse]

/-- In a valid expansion, consecutive occurrences are linked iff they lie in one block. -/
theorem olink_iff_blocks {σ : List ℕ} (hσ : IsDOW σ) (hadm : Adm t ℓ σ)
    (hval : validB σ t = true) {x y : Occ} (hxy : Adj (occ t ℓ σ) x y) :
    OLink (occ t ℓ σ) x y ↔ ∃ b ∈ blocks t ℓ [] σ, Adj b x y := by
  constructor
  · intro h
    rcases (adj_occ hadm).1 hxy with ⟨k, hk, hb⟩ | ⟨k, hk, hs⟩
    · exact ⟨_, List.getElem_mem _, hb⟩
    · exfalso
      have := bdryB_of_olink hσ hadm hk (by rw [hs]; exact h)
      rw [validB_false hval k] at this
      exact Bool.false_ne_true this
  · rintro ⟨b, hb, h⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hb
    rw [getElem_blocks_nil] at h
    exact olink_of_adj_blk hσ (List.getElem_mem _) h

/-! ### Splitting a word into blocks -/

/-- Position `i` of `B.flatten` is followed by a position of the same block. -/
def inner : List (List β) → ℕ → Prop
  | [], _ => False
  | b :: B, i => i + 1 < b.length ∨ (b.length ≤ i ∧ inner B (i - b.length))

theorem inner_map (f : β → γ) : ∀ (B : List (List β)) (i : ℕ),
    inner (B.map (List.map f)) i ↔ inner B i
  | [], _ => Iff.rfl
  | b :: B, i => by simp [inner, inner_map f B]

theorem inner_iff_adj : ∀ (B : List (List β)), B.flatten.Nodup → ∀ i (hi : i + 1 < B.flatten.length),
    inner B i ↔ ∃ b ∈ B, Adj b B.flatten[i] B.flatten[i + 1]
  | [], _, i, hi => by simp at hi
  | b :: B, hnd, i, hi => by
    simp only [List.flatten_cons] at hi hnd ⊢
    have hdisj : ∀ x ∈ b, x ∉ B.flatten := fun x hx hx' =>
      (List.nodup_append.1 hnd).2.2 x hx x hx' rfl
    simp only [inner]
    by_cases h1 : i + 1 < b.length
    · simp only [h1, true_or, true_iff]
      refine ⟨b, by simp, adj_iff_getElem.2 ⟨i, h1, ?_, ?_⟩⟩
      · rw [List.getElem_append_left (by omega)]
      · rw [List.getElem_append_left h1]
    by_cases h2 : b.length ≤ i
    · have ih := inner_iff_adj B (List.nodup_append.1 hnd).2.1 (i - b.length)
        (by rw [List.length_append] at hi; omega)
      have ex : (b ++ B.flatten)[i] = B.flatten[i - b.length]'(by
          rw [List.length_append] at hi; omega) := List.getElem_append_right h2
      have ey : (b ++ B.flatten)[i + 1] = B.flatten[i - b.length + 1]'(by
          rw [List.length_append] at hi; omega) := by
        rw [List.getElem_append_right (by omega)]; congr 1; omega
      rw [ex, ey]
      simp only [h1, h2, true_and, false_or, ih, List.mem_cons, exists_eq_or_imp]
      constructor
      · exact Or.inr
      · rintro (h | h)
        · exact absurd (List.getElem_mem _) (hdisj _ h.mem_left)
        · exact h
    · simp only [h1, h2, false_and, or_self, List.mem_cons, exists_eq_or_imp, false_iff,
        not_or, not_exists, not_and]
      have hi1 : i + 1 = b.length := by omega
      rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      refine ⟨fun h => hdisj _ h.mem_right (List.getElem_mem _), fun b' hb' h => ?_⟩
      exact hdisj _ (List.getElem_mem _) (List.mem_flatten.2 ⟨b', hb', h.mem_left⟩)

/-- Split a word into blocks, cutting after each position `i` (counted from `off`) where `p` is
false. -/
def splitAux (p : ℕ → Bool) : ℕ → List β → List (List β)
  | _, [] => []
  | _, [a] => [[a]]
  | i, a :: b :: l =>
    match splitAux p (i + 1) (b :: l) with
    | [] => [[a]]
    | c :: r => if p i then (a :: c) :: r else [a] :: c :: r

theorem splitAux_eq (p : ℕ → Bool) : ∀ (n : ℕ) (B : List (List β)) (off : ℕ),
    B.flatten.length ≤ n → (∀ b ∈ B, b ≠ []) →
    (∀ i, i + 1 < B.flatten.length → (p (off + i) = true ↔ inner B i)) →
    splitAux p off B.flatten = B := by
  intro n
  induction n with
  | zero =>
    intro B off hn hne _
    cases B with
    | nil => rfl
    | cons b B =>
      have := hne b (by simp)
      simp at hn; exact absurd hn.1 this
  | succ n ih =>
    intro B off hn hne hp
    cases B with
    | nil => rfl
    | cons b B =>
      obtain ⟨a, b', rfl⟩ := List.exists_cons_of_ne_nil (hne b (by simp))
      cases b' with
      | nil =>
        cases B with
        | nil => rfl
        | cons c B =>
          obtain ⟨c0, c', rfl⟩ := List.exists_cons_of_ne_nil (hne c (by simp))
          have hB := ih ((c0 :: c') :: B) (off + 1) (by simp at hn ⊢; omega)
            (fun b hb => hne b (by simp [hb])) (fun i hi => by
              have := hp (i + 1) (by simp at hi ⊢; omega)
              rw [show off + (i + 1) = off + 1 + i by omega] at this
              rw [this]; simp [inner])
          have hp0 := hp 0 (by simp)
          simp only [inner, List.length_singleton, lt_self_iff_false, nonpos_iff_eq_zero,
            one_ne_zero, false_and, or_self, iff_false, Nat.add_zero] at hp0
          simp only [List.flatten_cons, List.cons_append, List.nil_append] at hB ⊢
          rw [splitAux, hB]
          simp [hp0]
      | cons a2 b'' =>
        have hB := ih ((a2 :: b'') :: B) (off + 1) (by simp at hn ⊢; omega)
          (fun b hb => by
            rcases List.mem_cons.1 hb with rfl | hb
            · simp
            · exact hne b (by simp [hb])) (fun i hi => by
            have := hp (i + 1) (by simp at hi ⊢; omega)
            rw [show off + (i + 1) = off + 1 + i by omega] at this
            rw [this]
            simp only [inner, List.length_cons]
            rw [show i + 1 - (b''.length + 1 + 1) = i - (b''.length + 1) by omega]
            constructor
            · rintro (h | ⟨h, h'⟩)
              · left; omega
              · right; exact ⟨by omega, h'⟩
            · rintro (h | ⟨h, h'⟩)
              · left; omega
              · right; exact ⟨by omega, h'⟩)
        have hp0 := hp 0 (by simp)
        simp only [inner, List.length_cons, Nat.add_zero] at hp0
        have hp0' : p off = true := hp0.2 (Or.inl (by omega))
        simp only [List.flatten_cons, List.cons_append] at hB ⊢
        rw [splitAux, hB]
        simp [hp0']

/-! ### The blocks of a valid expansion are read off the word -/

theorem flatten_blocks_map (σ : List ℕ) (f : ℕ × ℕ → γ) :
    ((blocks t ℓ [] σ).map (List.map (f ∘ Occ.sym))).flatten = (expand t ℓ σ).map f := by
  simp [expand, occ, List.map_flatten, List.map_map]

open Classical in
/-- The blocks of a valid expansion, renamed by `h`, are the pieces of the word between
unlinked consecutive positions. -/
theorem split_expand {σ : List ℕ} (hσ : IsDOW σ) (hadm : Adm t ℓ σ) (hval : validB σ t = true)
    {h : ℕ × ℕ → γ} (hh : Set.InjOn h {p | p ∈ expand t ℓ σ}) :
    splitAux (fun i => decide (WLink ((expand t ℓ σ).map h) i)) 0 ((expand t ℓ σ).map h) =
      (blocks t ℓ [] σ).map (List.map (h ∘ Occ.sym)) := by
  conv_lhs => arg 3; rw [← flatten_blocks_map]
  apply splitAux_eq _ _ _ 0 le_rfl
  · intro b hb
    obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
    simpa using blocks_ne_nil hadm b' hb'
  · intro i hi
    rw [flatten_blocks_map] at hi
    have hO := hσ.occ_nodup (t := t) (ℓ := ℓ)
    have hi' : i + 1 < (occ t ℓ σ).length := by simpa [expand] using hi
    simp only [zero_add, decide_eq_true_eq]
    rw [wlink_map hh, inner_map, expand, wlink_sym hO hi',
      olink_iff_blocks hσ hadm hval (adj_iff_getElem.2 ⟨i, hi', rfl, rfl⟩)]
    exact (inner_iff_adj _ hO i hi').symm

theorem mem_expand_of {σ : List ℕ} (hσ : IsDOW σ) {c j : ℕ} (hc : c ∈ σ) (hj : j < ℓ c) :
    (c, j) ∈ expand t ℓ σ :=
  List.mem_map.2 ⟨(c, j, false), hσ.mem_occ_iff.2 ⟨hc, hj⟩, rfl⟩

/-- The symbols of chain `c`, renamed by `h`. -/
def chainSet [DecidableEq γ] (ℓ : ℕ → ℕ) (h : ℕ × ℕ → γ) (c : ℕ) : Finset γ :=
  ((List.range (ℓ c)).map (fun j => h (c, j))).toFinset

theorem canonize_keys [DecidableEq γ] {σ : List ℕ} (hσ : IsDOW σ) (hadm : Adm t ℓ σ)
    (hcan : IsCanon σ) {h : ℕ × ℕ → γ} (hh : Set.InjOn h {p | p ∈ expand t ℓ σ}) :
    canonize (((blocks t ℓ [] σ).map (List.map (h ∘ Occ.sym))).map List.toFinset) = σ := by
  have hk : ((blocks t ℓ [] σ).map (List.map (h ∘ Occ.sym))).map List.toFinset =
      σ.map (chainSet ℓ h) := by
    apply List.ext_getElem (by simp)
    intro k h1 h2
    have hk : k < σ.length := by simpa using h2
    simp only [List.getElem_map, getElem_blocks_nil, chainSet]
    ext z
    simp only [List.mem_toFinset, List.mem_map, Function.comp_apply, mem_blk, List.mem_range]
    constructor
    · rintro ⟨o, ⟨e1, e2, -⟩, rfl⟩
      exact ⟨o.2.1, e1 ▸ e2, by rw [← e1]; rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(σ[k], j, _), ⟨rfl, hj, rfl⟩, rfl⟩
  rw [hk, canonize_map, hcan.canonize_eq]
  intro c hc c' hc' e
  have h0 : h (c, 0) ∈ chainSet ℓ h c' := by
    rw [← e]; simp [chainSet]; exact ⟨0, hadm.pos hc, rfl⟩
  simp only [chainSet, List.mem_toFinset, List.mem_map, List.mem_range] at h0
  obtain ⟨j, hj, ej⟩ := h0
  have := hh (mem_expand_of hσ hc' hj) (mem_expand_of hσ hc (hadm.pos hc)) ej
  exact (congrArg Prod.fst this).symm

theorem blk_map_sym (c : ℕ) (s : Bool) :
    (blk t ℓ c s).map Occ.sym = if s = true ∧ t c = .N then
      ((List.range (ℓ c)).map (fun j => (c, j))).reverse
    else (List.range (ℓ c)).map (fun j => (c, j)) := by
  unfold blk fwd
  split_ifs <;> simp [List.map_reverse, Occ.sym, Function.comp_def]

theorem reverse_ne_self {l : List β} (hl : l.Nodup) (h2 : 2 ≤ l.length) : l.reverse ≠ l := by
  intro e
  have h0 : l.reverse[0]'(by simp; omega) = l[0]'(by omega) := by simp only [e]
  rw [List.getElem_reverse] at h0
  have := (List.Nodup.getElem_inj_iff hl).1 h0
  omega

/-- **Uniqueness of the valid skeleton.** Two valid canonical typed skeletons whose expansions
are the same word up to renaming symbols are equal, with the same types and lengths. -/
theorem skeleton_unique [DecidableEq γ] {σ σ' : List ℕ} {t' : ℕ → Ty} {ℓ' : ℕ → ℕ}
    (hσ : IsDOW σ) (hadm : Adm t ℓ σ) (hval : validB σ t = true) (hcan : IsCanon σ)
    (hσ' : IsDOW σ') (hadm' : Adm t' ℓ' σ') (hval' : validB σ' t' = true) (hcan' : IsCanon σ')
    {h h' : ℕ × ℕ → γ} (hh : Set.InjOn h {p | p ∈ expand t ℓ σ})
    (hh' : Set.InjOn h' {p | p ∈ expand t' ℓ' σ'})
    (hW : (expand t ℓ σ).map h = (expand t' ℓ' σ').map h') :
    σ = σ' ∧ ∀ c ∈ σ, t c = t' c ∧ ℓ c = ℓ' c := by
  have hB : (blocks t ℓ [] σ).map (List.map (h ∘ Occ.sym)) =
      (blocks t' ℓ' [] σ').map (List.map (h' ∘ Occ.sym)) := by
    rw [← split_expand hσ hadm hval hh, ← split_expand hσ' hadm' hval' hh', hW]
  have hσσ : σ = σ' := by
    rw [← canonize_keys hσ hadm hcan hh, ← canonize_keys hσ' hadm' hcan' hh', hB]
  subst hσσ
  refine ⟨rfl, fun c hc => ?_⟩
  have L : ∀ k (hk : k < σ.length), ((blk t ℓ σ[k] (flagAt σ k hk)).map Occ.sym).map h =
      ((blk t' ℓ' σ[k] (flagAt σ k hk)).map Occ.sym).map h' := by
    intro k hk
    have := List.getElem_of_eq hB (by simpa using hk)
    simpa [getElem_blocks_nil, List.map_map] using this
  obtain ⟨k1, hk1, e1, f1⟩ := hσ.exists_pos hc false
  obtain ⟨k2, hk2, e2, f2⟩ := hσ.exists_pos hc true
  have L1 := L k1 hk1
  have L2 := L k2 hk2
  rw [e1, f1, blk_map_sym, blk_map_sym] at L1
  rw [e2, f2, blk_map_sym, blk_map_sym] at L2
  simp only [Bool.false_eq_true, false_and, ite_false, true_and] at L1 L2
  simp only [apply_ite (List.map h), apply_ite (List.map h'), List.map_reverse] at L2
  have hl : ℓ c = ℓ' c := by simpa using congrArg List.length L1
  refine ⟨?_, hl⟩
  set Q := ((List.range (ℓ c)).map (fun j => (c, j))).map h with hQ
  have hQ' : ((List.range (ℓ' c)).map (fun j => (c, j))).map h' = Q := L1.symm
  rw [hQ'] at L2
  by_cases h1 : ℓ c = 1
  · have a : t c = .one := by
      by_contra hne; have := (hadm c hc).2 hne; omega
    have b : t' c = .one := by
      by_contra hne; have := (hadm' c hc).2 hne; omega
    rw [a, b]
  · have a : t c ≠ .one := fun e => h1 ((hadm c hc).1 e)
    have b : t' c ≠ .one := fun e => h1 (hl ▸ (hadm' c hc).1 e)
    have hQnd : Q.Nodup := by
      refine List.Nodup.map_on ?_ ((List.nodup_range).map (fun a b e => by simpa using e))
      intro x hx y hy e
      simp only [List.mem_map, List.mem_range] at hx hy
      obtain ⟨i, hi, rfl⟩ := hx
      obtain ⟨j, hj, rfl⟩ := hy
      exact hh (mem_expand_of hσ hc hi) (mem_expand_of hσ hc hj) e
    have hQl : 2 ≤ Q.length := by simp [Q]; have := (hadm c hc).2 a; omega
    have hr := reverse_ne_self hQnd hQl
    cases e : t c <;> cases e' : t' c <;> simp only [e, e', reduceCtorEq, ite_true, ite_false]
      at L2 a b ⊢ <;> first | exact absurd rfl a | exact absurd rfl b | exact hr L2 |
        exact hr L2.symm

end DOW
