module

public import problems.dow_recurrence_index.lean.links

/-!
# The criterion for index two

For a valid typed skeleton `σ` (Proposition 3.2 of the write-up):

  `PI(E(σ)) = 2 ↔ σ has at least two chains and deleting some chain leaves a single chain.`

The first reduction of a sequence `w → w₁ → ε` deletes a pattern, whose consecutive symbols are
linked, so it lies inside one maximal chain; deleting that whole chain leaves a single chain or
the empty word.
-/

@[expose] public section

namespace DOW

variable {β : Type*} {t : ℕ → Ty} {ℓ : ℕ → ℕ}

theorem Adj.infix {l : List β} {x y : β} (h : Adj l x y) (p q : List β) :
    Adj (p ++ l ++ q) x y := by
  obtain ⟨l₁, l₂, rfl⟩ := h; exact ⟨p ++ l₁, l₂ ++ q, by simp⟩

theorem nodup_parts {u a v b z : List β} (h : (u ++ a ++ v ++ b ++ z).Nodup) :
    a.Nodup ∧ b.Nodup ∧ ∀ o ∈ a, o ∉ b := by
  have hs : (a ++ b).Sublist (u ++ a ++ v ++ b ++ z) := by
    simp only [List.append_assoc]
    exact (List.Sublist.append_left ((List.sublist_append_left b z).trans
      (List.sublist_append_right v _)) a).trans (List.sublist_append_right u _)
  have := h.sublist hs
  rw [List.nodup_append] at this
  exact ⟨this.1, this.2.1, fun o ho hb => this.2.2 o ho o hb rfl⟩

/-- If every adjacent pair of `l` has the same value under `f`, all entries do. -/
theorem eq_of_adj_chain {γ : Type*} {l : List β} (f : β → γ)
    (h : ∀ x y, Adj l x y → f x = f y) : ∀ x ∈ l, ∀ z ∈ l, f x = f z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ih' := ih (fun x y hxy => h x y (adj_cons.2 (Or.inr hxy)))
    have ha : ∀ x ∈ l, f x = f a := by
      cases l with
      | nil => simp
      | cons b l =>
        intro x hx
        rw [ih' x hx b (by simp)]
        exact (h a b (adj_cons.2 (Or.inl ⟨rfl, rfl⟩))).symm
    have hall : ∀ x ∈ a :: l, f x = f a := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · rfl
      · exact ha x hx
    intro x hx z hz
    rw [hall x hx, hall z hz]

/-! ### Twin blocks: the two copies of a pattern -/

theorem twin_eq {A A' : List Occ} (hd : ∀ o ∈ A, o ∉ A')
    (h : A'.map Occ.sym = A.map Occ.sym) : A' = A.map Occ.oth := by
  have hlen : A'.length = A.length := by simpa using congrArg List.length h
  apply List.ext_getElem (by simp [hlen])
  intro i h1 h2
  have e : A'[i].sym = A[i].sym := by
    have := List.getElem_of_eq h (by simpa using h1)
    simpa using this
  rw [List.getElem_map]
  exact Occ.eq_oth_of_sym e.symm (fun e' => hd _ (List.getElem_mem _)
    (by rw [e']; exact List.getElem_mem _))

/-- Consecutive occurrences of one copy of a pattern are linked. -/
theorem olink_twin {O A A' : List Occ} (hA : A.Nodup) (hd : ∀ o ∈ A, o ∉ A')
    (hsym : A'.map Occ.sym = A.map Occ.sym ∨ A'.map Occ.sym = (A.map Occ.sym).reverse)
    (hOA : ∀ x y, Adj A x y → Adj O x y) (hOA' : ∀ x y, Adj A' x y → Adj O x y)
    {x y : Occ} (h : Adj A x y) : OLink O x y := by
  have hA'eq : A' = A.map Occ.oth ∨ A' = (A.map Occ.oth).reverse := by
    rcases hsym with e | e
    · exact Or.inl (twin_eq hd e)
    · right
      have := twin_eq (A := A.reverse) (A' := A') (fun o ho => hd o (List.mem_reverse.1 ho))
        (by rw [e, List.map_reverse])
      rw [this, List.map_reverse]
  refine ⟨hOA x y h, ?_, ?_⟩
  · intro e
    have hy : y = x.oth := Occ.eq_oth_of_sym e (h.ne hA)
    have hxA' : x.oth ∈ A' := by
      rcases hA'eq with rfl | rfl
      · exact List.mem_map.2 ⟨x, h.mem_left, rfl⟩
      · exact List.mem_reverse.2 (List.mem_map.2 ⟨x, h.mem_left, rfl⟩)
    exact hd y h.mem_right (hy ▸ hxA')
  · rcases hA'eq with rfl | rfl
    · left; exact hOA' _ _ (h.map Occ.oth)
    · right; exact hOA' _ _ (adj_reverse.2 (h.map Occ.oth))

/-! ### Links in a valid expansion stay inside a chain -/

theorem validB_false {σ : List ℕ} (hval : validB σ t = true) (k : ℕ) : bdryB σ t k = false :=
  validB_iff.1 hval k

theorem label_eq_of_olink {σ : List ℕ} (hσ : IsDOW σ) (hadm : Adm t ℓ σ)
    (hval : validB σ t = true) {x y : Occ} (h : OLink (occ t ℓ σ) x y) : x.1 = y.1 := by
  rcases (adj_occ hadm).1 h.1 with ⟨k, hk, hb⟩ | ⟨k, hk, hs⟩
  · have m1 := (mem_blocks_getElem _).1 hb.mem_left
    have m2 := (mem_blocks_getElem _).1 hb.mem_right
    exact m1.1.trans m2.1.symm
  · exfalso
    have := bdryB_of_olink hσ hadm hk (by rw [hs]; exact h)
    rw [validB_false hval k] at this
    exact Bool.false_ne_true this

/-- In a valid expansion, the symbols of a repeat or return pattern lie in one chain. -/
theorem pattern_label {σ : List ℕ} (hσ : IsDOW σ) (hadm : Adm t ℓ σ)
    (hval : validB σ t = true) {u a v b z : List (ℕ × ℕ)} (hb : b = a ∨ b = a.reverse)
    (h : expand t ℓ σ = u ++ a ++ v ++ b ++ z) : ∀ x ∈ a, ∀ y ∈ a, x.1 = y.1 := by
  unfold expand at h
  obtain ⟨u', a', v', b', z', hO, -, rfl, -, hb', -⟩ := map_eq_append5 h
  have hnd := hσ.occ_nodup (t := t) (ℓ := ℓ)
  rw [hO] at hnd
  obtain ⟨ha', -, hd⟩ := nodup_parts hnd
  have hlab : ∀ x ∈ a', ∀ y ∈ a', x.1 = y.1 := by
    apply eq_of_adj_chain (fun o : Occ => o.1)
    intro x y hxy
    apply label_eq_of_olink hσ hadm hval
    rw [hO]
    refine olink_twin ha' hd ?_ ?_ ?_ hxy
    · rcases hb with e | e
      · exact Or.inl (hb'.trans e)
      · exact Or.inr (hb'.trans e)
    · intro x y h
      simpa [List.append_assoc] using h.infix u' (v' ++ b' ++ z')
    · intro x y h
      simpa [List.append_assoc] using h.infix (u' ++ a' ++ v') z'
  intro x hx y hy
  obtain ⟨x', hx', rfl⟩ := List.mem_map.1 hx
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
  exact hlab x' hx' y' hy'

/-! ### A single chain has at most one unlinked adjacency -/

theorem sc_olink {O : List Occ} (hO : O.Nodup) (h : SC (O.map Occ.sym)) {x y x' y' : Occ}
    (h1 : Adj O x y) (n1 : ¬ OLink O x y) (h2 : Adj O x' y') (n2 : ¬ OLink O x' y') :
    x = x' := by
  obtain ⟨a, -, ha⟩ := h
  have key : ∃ O₁ O₂, O = O₁ ++ O₂ ∧ (O₂.map Occ.sym = O₁.map Occ.sym ∨
      O₂.map Occ.sym = (O₁.map Occ.sym).reverse) := by
    rcases ha with e | e <;> obtain ⟨O₁, O₂, rfl, e1, e2⟩ := List.map_eq_append_iff.1 e
    · exact ⟨O₁, O₂, rfl, Or.inl (e2.trans e1.symm)⟩
    · exact ⟨O₁, O₂, rfl, Or.inr (by rw [e2, e1])⟩
  obtain ⟨O₁, O₂, rfl, hs⟩ := key
  rw [List.nodup_append] at hO
  obtain ⟨n₁, n₂, hd⟩ := hO
  have hd₁ : ∀ o ∈ O₁, o ∉ O₂ := fun o ho ho' => hd o ho o ho' rfl
  have hd₂ : ∀ o ∈ O₂, o ∉ O₁ := fun o ho ho' => hd o ho' o ho rfl
  have hs' : O₁.map Occ.sym = O₂.map Occ.sym ∨
      O₁.map Occ.sym = (O₂.map Occ.sym).reverse := by
    rcases hs with e | e
    · exact Or.inl e.symm
    · right; rw [e, List.reverse_reverse]
  have seam_of : ∀ x y, Adj (O₁ ++ O₂) x y → ¬ OLink (O₁ ++ O₂) x y →
      O₁.getLast? = some x := by
    intro x y hxy hn
    rcases adj_append.1 hxy with h | h | ⟨h, -⟩
    · exact absurd (olink_twin n₁ hd₁ hs (fun _ _ e => adj_append.2 (Or.inl e))
        (fun _ _ e => adj_append.2 (Or.inr (Or.inl e))) h) hn
    · exact absurd (olink_twin n₂ hd₂ hs' (fun _ _ e => adj_append.2 (Or.inr (Or.inl e)))
        (fun _ _ e => adj_append.2 (Or.inl e)) h) hn
    · exact h
  exact Option.some_injective _ ((seam_of x y h1 n1).symm.trans (seam_of x' y' h2 n2))

theorem seam_fst_inj {σ : List ℕ} (hσ : IsDOW σ) (hadm : Adm t ℓ σ) {k k' : ℕ}
    (hk : k < σ.length) (hk' : k' < σ.length) (h : (seam t ℓ σ k).1 = (seam t ℓ σ k').1) :
    k = k' := by
  simp only [seam, lastOf_blocks hadm hk, lastOf_blocks hadm hk', Prod.mk.injEq] at h
  exact hσ.pos_eq hk hk' h.1 (by simpa [flagAt] using h.2.2)

theorem adj_seam {σ : List ℕ} (hadm : Adm t ℓ σ) {k : ℕ} (hk : k + 1 < σ.length) :
    Adj (occ t ℓ σ) (seam t ℓ σ k).1 (seam t ℓ σ k).2 :=
  (adj_occ hadm).2 (Or.inr ⟨k, hk, rfl⟩)

/-- In a single chain, at most one block boundary fails `bdryB`. -/
theorem sc_bdry {σ : List ℕ} (hσ : IsDOW σ) (hadm : Adm t ℓ σ) (hsc : SC (expand t ℓ σ))
    {k k' : ℕ} (hk : k + 1 < σ.length) (hk' : k' + 1 < σ.length) (n : bdryB σ t k = false)
    (n' : bdryB σ t k' = false) : k = k' := by
  have nl : ∀ j (hj : j + 1 < σ.length), bdryB σ t j = false →
      ¬ OLink (occ t ℓ σ) (seam t ℓ σ j).1 (seam t ℓ σ j).2 := fun j hj hn hl => by
    rw [bdryB_of_olink hσ hadm hj hl] at hn; exact absurd hn (by decide)
  exact seam_fst_inj hσ hadm (by omega) (by omega)
    (sc_olink hσ.occ_nodup hsc (adj_seam hadm hk) (nl k hk n) (adj_seam hadm hk')
      (nl k' hk' n'))

theorem sc_valid_length {σ : List ℕ} (hσ : IsDOW σ) (hadm : Adm t ℓ σ)
    (hval : validB σ t = true) (hsc : SC (expand t ℓ σ)) : σ.length ≤ 2 := by
  by_contra h
  have := sc_bdry hσ hadm hsc (k := 0) (k' := 1) (by omega) (by omega) (validB_false hval 0)
    (validB_false hval 1)
  omega

theorem IsDOW.eq_pair {σ : List ℕ} (hσ : IsDOW σ) (hne : σ ≠ []) (h : σ.length ≤ 2) :
    ∃ c, σ = [c, c] := by
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil σ hne
  obtain ⟨σ₁, σ₂, σ₃, rfl, -, -, -⟩ := hσ.split hc
  simp only [List.length_append, List.length_cons] at h
  refine ⟨c, ?_⟩
  rw [List.length_eq_zero_iff.1 (by omega : σ₁.length = 0),
    List.length_eq_zero_iff.1 (by omega : σ₂.length = 0),
    List.length_eq_zero_iff.1 (by omega : σ₃.length = 0)]
  rfl

theorem sc_pair (c : ℕ) (hc : 1 ≤ ℓ c) : SC (expand t ℓ [c, c]) := by
  have : expand t ℓ [c, c] = (blk t ℓ c false).map Occ.sym ++ (blk t ℓ c true).map Occ.sym := by
    simp [expand, occ]
  rw [this]
  refine ⟨(blk t ℓ c false).map Occ.sym, by simpa using blk_ne_nil hc, ?_⟩
  rcases blk_true_sym (t := t) (ℓ := ℓ) c with e | e
  · left; rw [e]
  · right; rw [e]

theorem expand_ne_nil {σ : List ℕ} (hσ : IsDOW σ) (hadm : Adm t ℓ σ) (hne : σ ≠ []) :
    expand t ℓ σ ≠ [] := by
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil σ hne
  have : ((c, 0, false) : Occ) ∈ occ t ℓ σ := hσ.mem_occ_iff.2 ⟨hc, hadm.pos hc⟩
  intro h
  unfold expand at h
  rw [List.map_eq_nil_iff] at h
  simp [h] at this

theorem Adm.filter {σ : List ℕ} (h : Adm t ℓ σ) (p : ℕ → Bool) : Adm t ℓ (σ.filter p) :=
  fun c hc => h c (List.mem_filter.1 hc).1

/-- **The criterion for index two** (Proposition 3.2), for a valid typed skeleton. -/
theorem pi2_iff {σ : List ℕ} (hσ : IsDOW σ) (hadm : Adm t ℓ σ) (hval : validB σ t = true)
    (hne : σ ≠ []) :
    patternIndex (expand t ℓ σ) = 2 ↔
      3 ≤ σ.length ∧ ∃ c ∈ σ, SC (expand t ℓ (σ.filter (fun a => a != c))) := by
  rw [patternIndex_eq_two]
  constructor
  · rintro ⟨-, hnsc, w', ⟨u, a, v, z, ha, hw, rfl⟩, hsc⟩
    have hlen : 3 ≤ σ.length := by
      by_contra h
      obtain ⟨c, rfl⟩ := hσ.eq_pair hne (by omega)
      exact hnsc (sc_pair c (hadm.pos (by simp)))
    refine ⟨hlen, ?_⟩
    have hlab : ∀ y ∈ a, ∀ y' ∈ a, y.1 = y'.1 := by
      rcases hw with e | e
      · exact pattern_label hσ hadm hval (Or.inl rfl) e
      · exact pattern_label hσ hadm hval (Or.inr rfl) e
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil a ha
    set c := x.1
    have hxE : x ∈ expand t ℓ σ := by rcases hw with e | e <;> rw [e] <;> simp [hx]
    have hc : c ∈ σ := by
      obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hxE
      exact label_mem_of_mem_blocks ho
    refine ⟨c, hc, ?_⟩
    have hfa : a.filter (fun y => y.1 != c) = [] :=
      List.filter_eq_nil_iff.2 (fun y hy => by simp [hlab y hy x hx, c])
    have hfa' : a.reverse.filter (fun y => y.1 != c) = [] := by
      rw [List.filter_reverse, hfa]; rfl
    have hE : expand t ℓ (σ.filter (fun a => a != c)) = (u ++ v ++ z).filter (fun y => y.1 != c) := by
      rw [expand_filter]
      rcases hw with e | e <;> rw [e] <;> simp [List.filter_append, hfa, hfa']
    rw [hE]
    rcases hsc.filter (fun y => y.1 != c) with h0 | h1
    · exfalso
      rw [← hE] at h0
      have hσ' : σ.filter (fun a => a != c) = [] := by
        by_contra hne'
        exact expand_ne_nil (hσ.filter _) (hadm.filter _) hne' h0
      have hall : ∀ y ∈ σ, y = c := by
        intro y hy
        by_contra hyc
        have : y ∈ σ.filter (fun a => a != c) := List.mem_filter.2 ⟨hy, by simp [hyc]⟩
        rw [hσ'] at this; simp at this
      have := hσ c hc
      rw [List.count_eq_length.2 (fun y hy => (hall y hy).symm)] at this
      omega
    · exact h1
  · rintro ⟨hlen, c, hc, hsc⟩
    refine ⟨expand_ne_nil hσ hadm hne, fun h => ?_, _, reduces_expand_filter hσ hadm hc, hsc⟩
    have := sc_valid_length hσ hadm hval h
    omega

end DOW
