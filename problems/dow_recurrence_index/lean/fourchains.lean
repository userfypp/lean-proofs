module

public import problems.dow_recurrence_index.lean.criterion

/-!
# At most four chains

Lemma 3.3 of the write-up: if `σ` is valid and deleting the chain `c` leaves a single chain,
then `σ` has at most four chains, that is `σ.length ≤ 8`.

Deleting `c` removes two blocks and creates at most two new adjacent pairs ("gaps"). In the
single chain `w - c`, all block boundaries but one are links. A link `x y` across a boundary of
`σ - c` joins two different chains of `σ`; if both `x y` and the partner pair (the other
occurrences) were adjacent in `w` already, they would form a link in `w`, which validity
forbids. So `x y` or its partner is a gap. Pairs determine boundaries, and partners determine
pairs, so there are at most `2 + 2` linked boundaries.
-/

@[expose] public section

namespace DOW

variable {t : ℕ → Ty} {ℓ : ℕ → ℕ}

theorem occ_split {σ₁ σ₂ σ₃ : List ℕ} {c : ℕ} (h1 : c ∉ σ₁) (h2 : c ∉ σ₂) (h3 : c ∉ σ₃) :
    ∃ X₁ X₂ X₃ : List Occ, occ t ℓ (σ₁ ++ c :: σ₂ ++ c :: σ₃) =
        X₁ ++ blk t ℓ c false ++ X₂ ++ blk t ℓ c true ++ X₃ ∧
      occ t ℓ ((σ₁ ++ c :: σ₂ ++ c :: σ₃).filter (fun a => a != c)) = X₁ ++ X₂ ++ X₃ := by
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
  refine ⟨X₁, X₂, X₃, hocc, ?_⟩
  rw [occ_filter, hocc]
  simp only [List.filter_append, hX₁, hX₂, hX₃, hb, List.append_nil]

/-- The pair of other occurrences of an adjacent pair, in the order in which they are
adjacent. -/
noncomputable def partner (O : List Occ) (p : Occ × Occ) : Occ × Occ :=
  open Classical in
  if Adj O p.1.oth p.2.oth then (p.1.oth, p.2.oth) else (p.2.oth, p.1.oth)

theorem adj_partner {O : List Occ} {x y : Occ} (h : OLink O x y) :
    Adj O (partner O (x, y)).1 (partner O (x, y)).2 := by
  unfold partner
  split_ifs with h'
  · exact h'
  · exact h.2.2.resolve_left h'

theorem partner_inj {O : List Occ} (hnd : O.Nodup) {p p' : Occ × Occ} (l1 : OLink O p.1 p.2)
    (l2 : OLink O p'.1 p'.2) (e : partner O p = partner O p') : p.1 = p'.1 := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := p'
  simp only [partner] at e l1 l2 ⊢
  split_ifs at e <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨e1, e2⟩ := e
  · exact Occ.oth_injective e1
  · have ex := Occ.oth_injective e1
    have ey := Occ.oth_injective e2
    subst ex ey
    exact absurd l2.1 (l1.1.not_symm hnd)
  · have ex := Occ.oth_injective e1
    have ey := Occ.oth_injective e2
    subst ex ey
    exact absurd l2.1 (l1.1.not_symm hnd)
  · exact Occ.oth_injective e2

open Classical in
/-- **At most four chains** (Lemma 3.3). -/
theorem length_le_eight {σ : List ℕ} (hσ : IsDOW σ) (hadm : Adm t ℓ σ)
    (hval : validB σ t = true) {c : ℕ} (hc : c ∈ σ)
    (hsc : SC (expand t ℓ (σ.filter (fun a => a != c)))) : σ.length ≤ 8 := by
  set σ' := σ.filter (fun a => a != c) with hσ'def
  have hσ' : IsDOW σ' := hσ.filter _
  have hadm' : Adm t ℓ σ' := hadm.filter _
  obtain ⟨σ₁, σ₂, σ₃, hsplit, h1, h2, h3⟩ := hσ.split hc
  have hlen : σ'.length + 2 = σ.length := by
    have : σ' = σ₁ ++ σ₂ ++ σ₃ := by
      rw [hσ'def, hsplit]
      simp only [List.filter_append, List.filter_cons, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte]
      rw [List.filter_eq_self.2 (fun a ha => by simp; rintro rfl; exact h1 ha),
        List.filter_eq_self.2 (fun a ha => by simp; rintro rfl; exact h2 ha),
        List.filter_eq_self.2 (fun a ha => by simp; rintro rfl; exact h3 ha)]
    rw [this, hsplit]; simp; omega
  obtain ⟨X₁, X₂, X₃, hO, hO'⟩ := occ_split (t := t) (ℓ := ℓ) h1 h2 h3
  rw [← hsplit] at hO hO'
  rw [← hσ'def] at hO'
  set O := occ t ℓ σ
  set O' := occ t ℓ σ'
  have hnd' : O'.Nodup := hσ'.occ_nodup
  -- adjacent pairs of the pieces are adjacent in `O`
  have aX₁ : ∀ u v, Adj X₁ u v → Adj O u v := fun u v h => by
    rw [hO]; simpa [List.append_assoc] using h.infix [] (blk t ℓ c false ++ X₂ ++ blk t ℓ c true ++ X₃)
  have aX₂ : ∀ u v, Adj X₂ u v → Adj O u v := fun u v h => by
    rw [hO]; simpa [List.append_assoc] using h.infix (X₁ ++ blk t ℓ c false) (blk t ℓ c true ++ X₃)
  have aX₃ : ∀ u v, Adj X₃ u v → Adj O u v := fun u v h => by
    rw [hO]; simpa [List.append_assoc] using h.infix (X₁ ++ blk t ℓ c false ++ X₂ ++ blk t ℓ c true) []
  -- the gaps
  let p₁ : Option (Occ × Occ) := X₁.getLast?.bind fun u => (X₂ ++ X₃).head?.map fun v => (u, v)
  let p₂ : Option (Occ × Occ) := X₂.getLast?.bind fun u => X₃.head?.map fun v => (u, v)
  let T : Finset (Occ × Occ) := p₁.toFinset ∪ p₂.toFinset
  have hT : T.card ≤ 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have a1 := Option.card_toFinset p₁
    have a2 := Option.card_toFinset p₂
    cases p₁ <;> cases p₂ <;> simp_all
  have newT : ∀ u v, Adj O' u v → ¬ Adj O u v → (u, v) ∈ T := by
    intro u v h hn
    rw [hO', List.append_assoc] at h
    rcases adj_append.1 h with h | h | ⟨e1, e2⟩
    · exact absurd (aX₁ u v h) hn
    · rcases adj_append.1 h with h | h | ⟨e1, e2⟩
      · exact absurd (aX₂ u v h) hn
      · exact absurd (aX₃ u v h) hn
      · simp [T, p₂, e1, e2]
    · simp [T, p₁, e1, e2]
  -- the boundaries of `σ'`
  let S := Finset.range (σ'.length - 1)
  let K₁ := S.filter fun k => ¬ OLink O' (seam t ℓ σ' k).1 (seam t ℓ σ' k).2
  let K₂ := S.filter fun k => OLink O' (seam t ℓ σ' k).1 (seam t ℓ σ' k).2
  have hS : ∀ k ∈ S, k + 1 < σ'.length := fun k hk => by
    simp only [S, Finset.mem_range] at hk; omega
  have hK₁ : K₁.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [K₁, Finset.mem_filter] at ha hb
    exact seam_fst_inj hσ' hadm' (by have := hS a ha.1; omega) (by have := hS b hb.1; omega)
      (sc_olink hnd' hsc (adj_seam hadm' (hS a ha.1)) ha.2 (adj_seam hadm' (hS b hb.1)) hb.2)
  -- a link across a boundary of `σ'` is a gap, or its partner is
  have key : ∀ k ∈ K₂, ¬ Adj O (seam t ℓ σ' k).1 (seam t ℓ σ' k).2 ∨
      ¬ Adj O (partner O' (seam t ℓ σ' k)).1 (partner O' (seam t ℓ σ' k)).2 := by
    intro k hk
    simp only [K₂, Finset.mem_filter] at hk
    obtain ⟨hkS, hl⟩ := hk
    have hk1 := hS k hkS
    by_contra hcon
    push_neg at hcon
    obtain ⟨a1, a2⟩ := hcon
    have hb := (bdryB_iff hk1).1 (bdryB_of_olink hσ' hadm' hk1 hl)
    have hlink : OLink O (seam t ℓ σ' k).1 (seam t ℓ σ' k).2 := by
      refine ⟨a1, hl.2.1, ?_⟩
      unfold partner at a2
      split_ifs at a2
      · exact Or.inl a2
      · exact Or.inr a2
    have := label_eq_of_olink hσ hadm hval hlink
    simp only [seam, lastOf_blocks hadm' (by omega : k < σ'.length), headOf_blocks hadm' hk1]
      at this
    exact hb.1 this
  let A := K₂.filter fun k => ¬ Adj O (seam t ℓ σ' k).1 (seam t ℓ σ' k).2
  let B := K₂.filter fun k => ¬ Adj O (partner O' (seam t ℓ σ' k)).1
    (partner O' (seam t ℓ σ' k)).2
  have hA : A.card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun k => seam t ℓ σ' k) ?_ ?_) hT
    · intro k hk
      simp only [A, K₂, Finset.mem_coe, Finset.mem_filter] at hk
      exact newT _ _ (adj_seam hadm' (hS k hk.1.1)) hk.2
    · intro k hk k' hk' e
      simp only [A, K₂, Finset.mem_coe, Finset.mem_filter] at hk hk'
      exact seam_fst_inj hσ' hadm' (by have := hS k hk.1.1; omega)
        (by have := hS k' hk'.1.1; omega) (congrArg Prod.fst e)
  have hB : B.card ≤ 2 := by
    refine le_trans (Finset.card_le_card_of_injOn (fun k => partner O' (seam t ℓ σ' k)) ?_ ?_) hT
    · intro k hk
      simp only [B, K₂, Finset.mem_coe, Finset.mem_filter] at hk
      exact newT _ _ (adj_partner hk.1.2) hk.2
    · intro k hk k' hk' e
      simp only [B, K₂, Finset.mem_coe, Finset.mem_filter] at hk hk'
      have l1 := hk.1.2
      have l2 := hk'.1.2
      apply seam_fst_inj hσ' hadm' (by have := hS k hk.1.1; omega)
        (by have := hS k' hk'.1.1; omega)
      exact partner_inj hnd' l1 l2 e
  have hK₂ : K₂.card ≤ 4 := by
    have : K₂ ⊆ A ∪ B := by
      intro k hk
      rcases key k hk with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hk, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hk, h⟩)
    exact (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans (by omega))
  have hsum := Finset.card_filter_add_card_filter_not
    (s := S) (fun k => OLink O' (seam t ℓ σ' k).1 (seam t ℓ σ' k).2)
  have : K₂.card + K₁.card = σ'.length - 1 := by
    rw [hsum]; simp [S]
  omega

end DOW
