module

public import problems.dow_recurrence_index.lean.criterion

/-!
# Merging chains

If a block boundary `k` of a typed skeleton satisfies `bdryB`, its two labels `x y` are adjacent
twice, as `x y … x y` (with types `P` or `1`) or as `x y … y x` (with types `N` or `1`). Merging
`y` into `x` gives a skeleton with one label less whose expansion is the same word up to renaming
the symbols. Iterating (`norm`) reaches a valid skeleton. This gives every DOW a valid skeleton
(the maximal chains), and decides from `σ` and `t` alone whether an expansion is a single chain.
-/

@[expose] public section

namespace DOW

variable {t : ℕ → Ty} {ℓ : ℕ → ℕ}

theorem blocks_congr_fun {σ s₁ s₂ : List ℕ} {t' : ℕ → Ty} {ℓ' : ℕ → ℕ}
    (h : ∀ c ∈ σ, (c ∈ s₁ ↔ c ∈ s₂) ∧ t c = t' c ∧ ℓ c = ℓ' c) :
    blocks t ℓ s₁ σ = blocks t' ℓ' s₂ σ := by
  induction σ generalizing s₁ s₂ with
  | nil => rfl
  | cons c σ ih =>
    obtain ⟨h1, h2, h3⟩ := h c (by simp)
    simp only [blocks_cons]
    congr 1
    · rw [show decide (c ∈ s₁) = decide (c ∈ s₂) from by simp [h1]]
      unfold blk fwd; rw [h2, h3]
    · refine ih (fun a ha => ?_)
      obtain ⟨g1, g2, g3⟩ := h a (by simp [ha])
      exact ⟨by simp [g1], g2, g3⟩

/-- Renaming the occurrences of `y` into the continuation of chain `x`, of length `a`. -/
def shiftL (x y a : ℕ) (o : Occ) : Occ := if o.1 = y then (x, a + o.2.1, o.2.2) else o

/-- The same renaming on symbols. -/
def shiftS (x y a : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := if p.1 = y then (x, a + p.2) else p

theorem sym_shiftL (x y a : ℕ) (o : Occ) : (shiftL x y a o).sym = shiftS x y a o.sym := by
  unfold shiftL shiftS Occ.sym; split_ifs <;> rfl

theorem map_shiftL_of_ne {x y a : ℕ} {X : List Occ} (h : ∀ o ∈ X, o.1 ≠ y) :
    X.map (shiftL x y a) = X := by
  conv_rhs => rw [← List.map_id X]
  exact List.map_congr_left (fun o ho => by simp [shiftL, h o ho])

theorem blk_of_ne_N {c : ℕ} {s : Bool} (h : t c ≠ .N) : blk t ℓ c s = fwd ℓ c s := by
  simp [blk, h]

theorem blk_true_of_ne_P {c : ℕ} (h1 : t c ≠ .P) (h2 : t c = .one → ℓ c = 1) :
    blk t ℓ c true = (fwd ℓ c true).reverse := by
  by_cases hN : t c = .N
  · simp [blk, hN]
  · have : t c = .one := by cases e : t c <;> simp_all
    rw [blk_of_ne_N hN]
    simp [fwd, h2 this]

theorem fwd_merge (x y : ℕ) (s : Bool) :
    fwd (Function.update ℓ x (ℓ x + ℓ y)) x s =
      fwd ℓ x s ++ (fwd ℓ y s).map (shiftL x y (ℓ x)) := by
  simp only [fwd, Function.update_self, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [shiftL]

theorem agree_blocks {x y : ℕ} {t' : ℕ → Ty} {ℓ' : ℕ → ℕ}
    (ht : ∀ c, c ≠ x → t' c = t c) (hl : ∀ c, c ≠ x → ℓ' c = ℓ c)
    {σ' : List ℕ} (hx : x ∉ σ') (hy : y ∉ σ') {s₁ s₂ : List ℕ}
    (hs : ∀ c ∈ σ', c ∈ s₁ ↔ c ∈ s₂) (a : ℕ) :
    (blocks t' ℓ' s₁ σ').flatten = ((blocks t ℓ s₂ σ').flatten).map (shiftL x y a) := by
  rw [map_shiftL_of_ne (fun o ho e => hy (by rw [← e]; exact label_mem_of_mem_blocks ho))]
  congr 1
  refine blocks_congr_fun (fun c hc => ⟨hs c hc, ?_, ?_⟩)
  · exact ht c (fun e => hx (e ▸ hc))
  · exact hl c (fun e => hx (e ▸ hc))

theorem map_shiftL_blk_x {x y a : ℕ} (hxy : x ≠ y) (s : Bool) :
    (blk t ℓ x s).map (shiftL x y a) = blk t ℓ x s :=
  map_shiftL_of_ne (fun o ho => by rw [(mem_blk.1 ho).1]; exact hxy)

theorem occ_merge_P {σ₁ σ₂ σ₃ : List ℕ} {x y : ℕ} (hxy : x ≠ y)
    (hx1 : x ∉ σ₁) (hx2 : x ∉ σ₂) (hx3 : x ∉ σ₃) (hy1 : y ∉ σ₁) (hy2 : y ∉ σ₂) (hy3 : y ∉ σ₃)
    (htx : t x ≠ .N) (hty : t y ≠ .N) :
    occ (Function.update t x .P) (Function.update ℓ x (ℓ x + ℓ y)) (σ₁ ++ x :: σ₂ ++ x :: σ₃) =
      (occ t ℓ (σ₁ ++ x :: y :: σ₂ ++ x :: y :: σ₃)).map (shiftL x y (ℓ x)) := by
  have ht : ∀ c, c ≠ x → Function.update t x .P c = t c := fun c h => Function.update_of_ne h _ _
  have hl : ∀ c, c ≠ x → Function.update ℓ x (ℓ x + ℓ y) c = ℓ c :=
    fun c h => Function.update_of_ne h _ _
  have hyx : y ≠ x := Ne.symm hxy
  simp only [occ, List.append_assoc, List.cons_append, blocks_append, blocks_cons,
    List.flatten_append, List.flatten_cons, List.map_append, List.mem_append, List.mem_reverse,
    List.mem_cons, List.not_mem_nil, hx1, hx2, hy1, hxy, hyx, or_false, false_or, or_true,
    decide_true, decide_false, List.reverse_cons, List.nil_append, List.reverse_append, true_or]
  rw [agree_blocks ht hl hx1 hy1 (s₂ := []) (fun _ _ => Iff.rfl) (ℓ x),
    agree_blocks ht hl hx2 hy2 (s₂ := y :: x :: (σ₁.reverse ++ []))
      (fun c hc => by simp [show c ≠ y from fun e => hy2 (e ▸ hc)]) (ℓ x),
    agree_blocks ht hl hx3 hy3 (s₂ := y :: x :: (σ₂.reverse ++ y :: x :: (σ₁.reverse ++ [])))
      (fun c hc => by simp [show c ≠ y from fun e => hy3 (e ▸ hc)]) (ℓ x)]
  have hb : ∀ s, blk (Function.update t x .P) (Function.update ℓ x (ℓ x + ℓ y)) x s =
      blk t ℓ x s ++ (blk t ℓ y s).map (shiftL x y (ℓ x)) := by
    intro s
    rw [blk_of_ne_N (by simp), blk_of_ne_N htx, blk_of_ne_N hty, fwd_merge]
  rw [hb false, hb true, map_shiftL_blk_x hxy, map_shiftL_blk_x hxy]
  simp only [List.append_assoc]

theorem occ_merge_N {σ₁ σ₂ σ₃ : List ℕ} {x y : ℕ} (hxy : x ≠ y)
    (hx1 : x ∉ σ₁) (hx2 : x ∉ σ₂) (hx3 : x ∉ σ₃) (hy1 : y ∉ σ₁) (hy2 : y ∉ σ₂) (hy3 : y ∉ σ₃)
    (htx : t x ≠ .P) (hty : t y ≠ .P) (hx1' : t x = .one → ℓ x = 1)
    (hy1' : t y = .one → ℓ y = 1) :
    occ (Function.update t x .N) (Function.update ℓ x (ℓ x + ℓ y)) (σ₁ ++ x :: σ₂ ++ x :: σ₃) =
      (occ t ℓ (σ₁ ++ x :: y :: σ₂ ++ y :: x :: σ₃)).map (shiftL x y (ℓ x)) := by
  have ht : ∀ c, c ≠ x → Function.update t x .N c = t c := fun c h => Function.update_of_ne h _ _
  have hl : ∀ c, c ≠ x → Function.update ℓ x (ℓ x + ℓ y) c = ℓ c :=
    fun c h => Function.update_of_ne h _ _
  have hyx : y ≠ x := Ne.symm hxy
  simp only [occ, List.append_assoc, List.cons_append, blocks_append, blocks_cons,
    List.flatten_append, List.flatten_cons, List.map_append, List.mem_append, List.mem_reverse,
    List.mem_cons, List.not_mem_nil, hx1, hx2, hy1, hy2, hxy, hyx, or_false, or_true,
    decide_true, decide_false, true_or]
  rw [agree_blocks ht hl hx1 hy1 (s₂ := []) (fun _ _ => Iff.rfl) (ℓ x),
    agree_blocks ht hl hx2 hy2 (s₂ := y :: x :: (σ₁.reverse ++ []))
      (fun c hc => by simp [show c ≠ y from fun e => hy2 (e ▸ hc)]) (ℓ x),
    agree_blocks ht hl hx3 hy3 (s₂ := x :: y :: (σ₂.reverse ++ y :: x :: (σ₁.reverse ++ [])))
      (fun c hc => by simp [show c ≠ y from fun e => hy3 (e ▸ hc)]) (ℓ x)]
  have hb0 : blk (Function.update t x .N) (Function.update ℓ x (ℓ x + ℓ y)) x false =
      blk t ℓ x false ++ (blk t ℓ y false).map (shiftL x y (ℓ x)) := by
    rw [blk_false, blk_false, blk_false, fwd_merge]
  have hb1 : blk (Function.update t x .N) (Function.update ℓ x (ℓ x + ℓ y)) x true =
      (blk t ℓ y true).map (shiftL x y (ℓ x)) ++ blk t ℓ x true := by
    rw [blk_true_of_ne_P (by simp) (by simp), blk_true_of_ne_P htx hx1',
      blk_true_of_ne_P hty hy1', fwd_merge, List.reverse_append, List.map_reverse]
  rw [hb0, hb1, map_shiftL_blk_x hxy, map_shiftL_blk_x hxy]
  simp only [List.append_assoc]

/-! ### One merge step -/

/-- The result of a merge: a DOW with two entries less, admissible for some lengths, whose
expansion is that of `σ` with the symbols renamed injectively. -/
def MergeRes (σ : List ℕ) (t : ℕ → Ty) (ℓ : ℕ → ℕ) (σ' : List ℕ) (t' : ℕ → Ty) : Prop :=
  ∃ ℓ' : ℕ → ℕ, ∃ g : ℕ × ℕ → ℕ × ℕ, IsDOW σ' ∧ Adm t' ℓ' σ' ∧ σ'.length + 2 = σ.length ∧
    Set.InjOn g {p | p ∈ expand t ℓ σ} ∧ expand t' ℓ' σ' = (expand t ℓ σ).map g

theorem mem_expand {σ : List ℕ} (hσ : IsDOW σ) {p : ℕ × ℕ} (hp : p ∈ expand t ℓ σ) :
    p.1 ∈ σ ∧ p.2 < ℓ p.1 := by
  obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
  exact hσ.mem_occ_iff.1 ho

theorem shiftS_injOn {σ : List ℕ} (hσ : IsDOW σ) {x y : ℕ} :
    Set.InjOn (shiftS x y (ℓ x)) {p | p ∈ expand t ℓ σ} := by
  intro p hp q hq h
  have hp' := mem_expand hσ hp
  have hq' := mem_expand hσ hq
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only [shiftS] at h hp' hq'
  split_ifs at h with h1 h2 h2 <;> simp only [Prod.mk.injEq] at h
  · subst h1 h2; simp only [Prod.mk.injEq, true_and]; omega
  · obtain ⟨rfl, rfl⟩ := h; omega
  · obtain ⟨rfl, rfl⟩ := h; omega
  · obtain ⟨rfl, rfl⟩ := h; rfl

theorem filter_ne_self {L : List ℕ} {y : ℕ} (h : y ∉ L) : L.filter (fun a => a != y) = L :=
  List.filter_eq_self.2 (fun a ha => by simp only [bne_iff_ne, ne_eq]; rintro rfl; exact h ha)

theorem notin_of_dow {A B C p : List ℕ} {x y : ℕ} (hxy : x ≠ y)
    (hσ : IsDOW (A ++ x :: y :: B ++ p ++ C)) (hp : p = [x, y] ∨ p = [y, x]) :
    x ∉ A ∧ x ∉ B ∧ x ∉ C ∧ y ∉ A ∧ y ∉ B ∧ y ∉ C := by
  have hx := hσ x (by simp)
  have hy := hσ y (by simp)
  have hyx : y ≠ x := Ne.symm hxy
  rcases hp with rfl | rfl <;>
  · simp only [List.count_append, List.count_cons, beq_iff_eq, hxy, hyx, ite_true, ite_false,
      List.count_nil] at hx hy
    simp only [← List.count_eq_zero]
    omega

theorem merge_res {A B C : List ℕ} {x y : ℕ} {ty : Ty} (hxy : x ≠ y)
    (hσ : IsDOW (A ++ x :: y :: B ++ (if ty = .P then [x, y] else [y, x]) ++ C))
    (hadm : Adm t ℓ (A ++ x :: y :: B ++ (if ty = .P then [x, y] else [y, x]) ++ C))
    (hty : ty ≠ .one)
    (hP : ty = .P → t x ≠ .N ∧ t y ≠ .N) (hN : ty = .N → t x ≠ .P ∧ t y ≠ .P) :
    MergeRes (A ++ x :: y :: B ++ (if ty = .P then [x, y] else [y, x]) ++ C) t ℓ
      ((A ++ x :: y :: B ++ (if ty = .P then [x, y] else [y, x]) ++ C).filter (fun a => a != y))
      (Function.update t x ty) := by
  set σ := A ++ x :: y :: B ++ (if ty = .P then [x, y] else [y, x]) ++ C with hσdef
  obtain ⟨hx1, hx2, hx3, hy1, hy2, hy3⟩ := notin_of_dow hxy hσ
    (by split_ifs <;> simp)
  have hyx : y ≠ x := Ne.symm hxy
  have hf : σ.filter (fun a => a != y) = A ++ x :: B ++ x :: C := by
    simp only [σ, List.filter_append, List.filter_cons, filter_ne_self hx1, filter_ne_self hy1,
      filter_ne_self hy2, filter_ne_self hy3, bne_iff_ne, ne_eq, hxy, hyx, not_false_eq_true,
      decide_true, decide_false, not_true_eq_false, ite_true, ite_false, List.filter_nil]
    split_ifs <;> simp [hxy, hyx]
  rw [hf]
  have hmx : x ∈ σ := by simp [σ]
  have hmy : y ∈ σ := by simp [σ]
  refine ⟨Function.update ℓ x (ℓ x + ℓ y), shiftS x y (ℓ x), ?_, ?_, ?_, shiftS_injOn hσ, ?_⟩
  · rw [← hf]; exact hσ.filter _
  · intro c hc
    by_cases hcx : c = x
    · subst hcx
      have := hadm.pos hmx
      have := hadm.pos hmy
      simp only [Function.update_self]
      exact ⟨fun h => absurd h hty, fun _ => by omega⟩
    · rw [Function.update_of_ne hcx, Function.update_of_ne hcx]
      refine hadm c ?_
      have : c ∈ σ.filter (fun a => a != y) := by rw [hf]; exact hc
      exact (List.mem_filter.1 this).1
  · simp only [σ]; split_ifs <;> simp <;> omega
  · unfold expand
    have : occ (Function.update t x ty) (Function.update ℓ x (ℓ x + ℓ y)) (A ++ x :: B ++ x :: C)
        = (occ t ℓ σ).map (shiftL x y (ℓ x)) := by
      by_cases h : ty = .P
      · subst h
        obtain ⟨h1, h2⟩ := hP rfl
        simp only [σ, ite_true]
        simpa using occ_merge_P (ℓ := ℓ) hxy hx1 hx2 hx3 hy1 hy2 hy3 h1 h2
      · have hN' : ty = .N := by cases ty <;> simp_all
        subst hN'
        obtain ⟨h1, h2⟩ := hN rfl
        simp only [σ, ite_eq_right h]
        simpa using occ_merge_N (ℓ := ℓ) hxy hx1 hx2 hx3 hy1 hy2 hy3 h1 h2
          (hadm x hmx).1 (hadm y hmy).1
    rw [this, List.map_map, List.map_map]
    exact List.map_congr_left (fun o _ => sym_shiftL x y (ℓ x) o)

/-! ### The merge step on a boundary -/

theorem decomp_two {σ : List ℕ} {i j : ℕ} (hij : i + 2 ≤ j) (hj : j + 1 < σ.length) :
    σ = σ.take i ++ σ[i] :: σ[i + 1] :: (σ.drop (i + 2)).take (j - (i + 2)) ++
      [σ[j], σ[j + 1]] ++ σ.drop (j + 2) := by
  conv_lhs => rw [← List.take_append_drop i σ]
  simp only [List.append_assoc]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  simp only [List.cons_append]
  congr 2
  conv_lhs => rw [← List.take_append_drop (j - (i + 2)) (σ.drop (i + 2))]
  congr 1
  rw [List.drop_drop, show i + 2 + (j - (i + 2)) = j by omega,
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  rfl

theorem idxOf_lt {A R : List ℕ} {x y : ℕ} (hxy : x ≠ y) (hx : x ∉ A) (hy : y ∉ A) :
    (A ++ x :: y :: R).idxOf x < (A ++ x :: y :: R).idxOf y := by
  rw [List.idxOf_append_of_notMem hx, List.idxOf_append_of_notMem hy, List.idxOf_cons_self,
    List.idxOf_cons_ne _ hxy, List.idxOf_cons_self]
  omega

/-- Merge the two labels at the boundary `k`: the label `y` met second disappears into `x`. -/
def mergeAt (σ : List ℕ) (t : ℕ → Ty) (k : ℕ) : List ℕ × (ℕ → Ty) :=
  let c := σ.getD k 0
  let d := σ.getD (k + 1) 0
  let x := if σ.idxOf c < σ.idxOf d then c else d
  let y := if σ.idxOf c < σ.idxOf d then d else c
  let ty := if (t c != .N && t d != .N && (List.range (σ.length - 1)).any (bdryP σ k)) = true
    then Ty.P else Ty.N
  (σ.filter (fun a => a != y), Function.update t x ty)

theorem mergeAt_spec {σ : List ℕ} (hσ : IsDOW σ) (hadm : Adm t ℓ σ) {k : ℕ}
    (hb : bdryB σ t k = true) : MergeRes σ t ℓ (mergeAt σ t k).1 (mergeAt σ t k).2 := by
  have hk : k + 1 < σ.length := by
    unfold bdryB at hb
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact hb.1.1
  have e1 : σ.getD k 0 = σ[k] := List.getD_eq_getElem _ _ (by omega)
  have e2 : σ.getD (k + 1) 0 = σ[k + 1] := List.getD_eq_getElem _ _ hk
  have hb' := (bdryB_iff hk).1 hb
  unfold mergeAt
  simp only [e1, e2]
  generalize hc : σ[k] = c at hb'
  generalize hd : σ[k + 1] = d at hb'
  obtain ⟨hcd, hb'⟩ := hb'
  -- the shapes `A x y B x y C` and `A x y B y x C` give the result
  have key : ∀ (A B C : List ℕ) (x y : ℕ) (ty : Ty), x ≠ y →
      σ = A ++ x :: y :: B ++ (if ty = .P then [x, y] else [y, x]) ++ C → ty ≠ .one →
      (ty = .P → t x ≠ .N ∧ t y ≠ .N) → (ty = .N → t x ≠ .P ∧ t y ≠ .P) →
      MergeRes σ t ℓ (σ.filter (fun a => a != y)) (Function.update t x ty) := by
    intro A B C x y ty hxy e h1 h2 h3
    subst e
    exact merge_res hxy hσ hadm h1 h2 h3
  by_cases hPc : (t c != .N && t d != .N && (List.range (σ.length - 1)).any (bdryP σ k)) = true
  · rw [ite_eq_left hPc]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hPc
    obtain ⟨⟨htc, htd⟩, hany⟩ := hPc
    obtain ⟨m, hm, hmk, hm1, hm2⟩ := (anyP_iff hk).1 hany
    rw [hc] at hm1; rw [hd] at hm2
    -- the two occurrences of `c d`, at positions `i < j`
    obtain ⟨i, j, hi, hj, hij, ei, ei1, ej, ej1⟩ : ∃ i j, ∃ (hi : i + 1 < σ.length)
        (hj : j + 1 < σ.length), i + 2 ≤ j ∧ σ[i] = c ∧ σ[i + 1] = d ∧ σ[j] = c ∧
          σ[j + 1] = d := by
      rcases lt_or_gt_of_ne hmk with h | h
      · refine ⟨m, k, hm, hk, ?_, hm1, hm2, hc, hd⟩
        by_contra h'
        have : k = m + 1 := by omega
        subst this
        exact hcd (hc.symm.trans hm2)
      · refine ⟨k, m, hk, hm, ?_, hc, hd, hm1, hm2⟩
        by_contra h'
        have : m = k + 1 := by omega
        subst this
        exact hcd (hm1.symm.trans hd)
    have e := decomp_two hij hj
    rw [ei, ei1, ej, ej1] at e
    have hlt : σ.idxOf c < σ.idxOf d := by
      rw [e]
      have := notin_of_dow hcd (e ▸ hσ) (Or.inl rfl)
      simpa [List.append_assoc] using idxOf_lt (R := _) hcd this.1 this.2.2.2.1
    rw [ite_eq_left hlt, ite_eq_left hlt]
    exact key _ _ _ c d .P hcd (by simpa using e) (by decide) (fun _ => ⟨htc, htd⟩)
      (fun h => absurd h (by decide))
  · rw [ite_eq_right hPc]
    have hN : t c ≠ .P ∧ t d ≠ .P ∧ ∃ m, ∃ hm : m + 1 < σ.length, m ≠ k + 1 ∧ m + 1 ≠ k ∧
        σ[m] = d ∧ σ[m + 1] = c := by
      rcases hb' with hb' | hb'
      · exfalso
        apply hPc
        obtain ⟨h1, h2, h3⟩ := hb'
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
        refine ⟨⟨h1, h2⟩, (anyP_iff hk).2 ?_⟩
        simp only [hc, hd] at h3 ⊢; exact h3
      · obtain ⟨a1, a2, m, hm, b1, b2, b3, b4⟩ := hb'
        exact ⟨a1, a2, m, hm, b1, b2, b3, b4.trans hc⟩
    obtain ⟨htc, htd, m, hm, hm1, hm2, ed, ec⟩ := hN
    have hmk : m ≠ k := fun h => hcd (by subst h; rw [← ed, ← hc])
    rcases lt_or_gt_of_ne hmk with h | h
    · -- `d c … c d`: `x = d`
      have e := decomp_two (i := m) (j := k) (by omega) hk
      rw [ed, ec, hc, hd] at e
      have hlt : σ.idxOf d < σ.idxOf c := by
        rw [e]
        have := notin_of_dow (Ne.symm hcd) (e ▸ hσ) (Or.inr rfl)
        simpa [List.append_assoc] using idxOf_lt (R := _) (Ne.symm hcd) this.1 this.2.2.2.1
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact key _ _ _ d c .N (Ne.symm hcd) (by simpa using e) (by decide)
        (fun h => absurd h (by decide)) (fun _ => ⟨htd, htc⟩)
    · have e := decomp_two (i := k) (j := m) (by omega) hm
      rw [ed, ec, hc, hd] at e
      have hlt : σ.idxOf c < σ.idxOf d := by
        rw [e]
        have := notin_of_dow hcd (e ▸ hσ) (Or.inr rfl)
        simpa [List.append_assoc] using idxOf_lt (R := _) hcd this.1 this.2.2.2.1
      rw [ite_eq_left hlt, ite_eq_left hlt]
      exact key _ _ _ c d .N hcd (by simpa using e) (by decide)
        (fun h => absurd h (by decide)) (fun _ => ⟨htc, htd⟩)

/-! ### Normalization -/

/-- The first boundary satisfying `bdryB`, if any. -/
def firstB (σ : List ℕ) (t : ℕ → Ty) : Option ℕ :=
  (List.range σ.length).find? (fun k => bdryB σ t k)

/-- Merge boundaries until the skeleton is valid, with fuel `n`. -/
def normAux : ℕ → List ℕ → (ℕ → Ty) → List ℕ × (ℕ → Ty)
  | 0, σ, t => (σ, t)
  | n + 1, σ, t =>
    match firstB σ t with
    | none => (σ, t)
    | some k => normAux n (mergeAt σ t k).1 (mergeAt σ t k).2

/-- The valid skeleton (maximal chains) of the expansion of `σ`. -/
def norm (σ : List ℕ) (t : ℕ → Ty) : List ℕ × (ℕ → Ty) := normAux σ.length σ t

/-- `σ'`, `t'` is a valid skeleton of the expansion of `σ`, `t`, up to renaming symbols. -/
def NormRes (σ : List ℕ) (t : ℕ → Ty) (ℓ : ℕ → ℕ) (σ' : List ℕ) (t' : ℕ → Ty) : Prop :=
  ∃ ℓ' : ℕ → ℕ, ∃ g : ℕ × ℕ → ℕ × ℕ, IsDOW σ' ∧ Adm t' ℓ' σ' ∧ validB σ' t' = true ∧
    Set.InjOn g {p | p ∈ expand t ℓ σ} ∧ expand t' ℓ' σ' = (expand t ℓ σ).map g

theorem normAux_spec : ∀ (n : ℕ) (σ : List ℕ) (t : ℕ → Ty) (ℓ : ℕ → ℕ), IsDOW σ → Adm t ℓ σ →
    σ.length ≤ n → NormRes σ t ℓ (normAux n σ t).1 (normAux n σ t).2 := by
  intro n
  induction n with
  | zero =>
    intro σ t ℓ hσ hadm hn
    have : σ = [] := List.length_eq_zero_iff.1 (by omega)
    subst this
    exact ⟨ℓ, id, hσ, hadm, rfl, fun _ _ _ _ h => h, by simp [normAux]⟩
  | succ n ih =>
    intro σ t ℓ hσ hadm hn
    simp only [normAux]
    split
    · rename_i h
      refine ⟨ℓ, id, hσ, hadm, ?_, fun _ _ _ _ h => h, by simp⟩
      rw [firstB, List.find?_eq_none] at h
      unfold validB
      rw [List.all_eq_true]
      intro k hk
      simpa using h k hk
    · rename_i k h
      have hb : bdryB σ t k = true := by simpa using List.find?_some h
      obtain ⟨ℓ₁, g₁, hσ₁, hadm₁, hlen, hinj₁, he₁⟩ := mergeAt_spec hσ hadm hb
      obtain ⟨ℓ₂, g₂, hσ₂, hadm₂, hval, hinj₂, he₂⟩ := ih _ _ ℓ₁ hσ₁ hadm₁ (by omega)
      refine ⟨ℓ₂, g₂ ∘ g₁, hσ₂, hadm₂, hval, ?_, by rw [he₂, he₁, List.map_map]⟩
      intro p hp q hq e
      apply hinj₁ hp hq
      apply hinj₂ _ _ e
      · show g₁ p ∈ expand _ ℓ₁ _; rw [he₁]; exact List.mem_map_of_mem hp
      · show g₁ q ∈ expand _ ℓ₁ _; rw [he₁]; exact List.mem_map_of_mem hq

theorem norm_spec {σ : List ℕ} (hσ : IsDOW σ) (hadm : Adm t ℓ σ) :
    NormRes σ t ℓ (norm σ t).1 (norm σ t).2 :=
  normAux_spec _ _ _ _ hσ hadm le_rfl

/-- Whether an expansion is a single chain depends only on the typed skeleton. -/
theorem sc_iff_norm {σ : List ℕ} (hσ : IsDOW σ) (hadm : Adm t ℓ σ) :
    SC (expand t ℓ σ) ↔ (norm σ t).1.length = 2 := by
  obtain ⟨ℓ', g, hσ', hadm', hval, hinj, he⟩ := norm_spec hσ hadm
  have hsc : SC (expand t ℓ σ) ↔ SC (expand (norm σ t).2 ℓ' (norm σ t).1) := by
    rw [he]; exact ⟨fun h => h.map, fun h => h.of_map hinj⟩
  rw [hsc]
  by_cases hne : (norm σ t).1 = []
  · rw [hne]
    simp only [List.length_nil, OfNat.zero_ne_ofNat, iff_false]
    intro h
    exact h.ne_nil (by simp [expand, occ])
  constructor
  · intro h
    obtain ⟨c, hc⟩ := hσ'.eq_pair hne (sc_valid_length hσ' hadm' hval h)
    rw [hc]; rfl
  · intro h
    obtain ⟨c, hc⟩ := hσ'.eq_pair hne (by omega)
    rw [hc]
    exact sc_pair c (hadm'.pos (by rw [hc]; simp))

/-- The decision procedure for index two on a valid typed skeleton. -/
def pi2B (σ : List ℕ) (t : ℕ → Ty) : Bool :=
  decide (3 ≤ σ.length) && σ.any (fun c => (norm (σ.filter (fun a => a != c)) t).1.length == 2)

theorem pi2B_iff {σ : List ℕ} (hσ : IsDOW σ) (hadm : Adm t ℓ σ) (hval : validB σ t = true)
    (hne : σ ≠ []) : patternIndex (expand t ℓ σ) = 2 ↔ pi2B σ t = true := by
  rw [pi2_iff hσ hadm hval hne, pi2B]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
  apply and_congr Iff.rfl
  apply exists_congr
  intro c
  apply and_congr Iff.rfl
  exact sc_iff_norm (hσ.filter _) (hadm.filter _)

end DOW
