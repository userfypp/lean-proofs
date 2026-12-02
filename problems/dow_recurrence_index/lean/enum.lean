module

public import problems.dow_recurrence_index.lean.unique
public import problems.dow_recurrence_index.lean.count

/-!
# The finite enumeration

The typed skeletons with index two have at most four chains (`length_le_eight`). We enumerate
the canonical DOWs `σ` with `r ≤ 4` labels and all type vectors, and keep those that are valid
and satisfy the criterion `pi2B`. The kernel checks (by `decide +kernel`, without
`native_decide`) that this list has no repetitions and that its numbers of skeletons with `r`
chains of which `s` are single chords are those of `scripts/families.py`:

  `r = 2`: 10, 8, 1;  `r = 3`: 28, 56, 32, 4;  `r = 4`: 14, 44, 50, 24, 4  (for `s = 0, 1, …`).
-/

@[expose] public section

namespace DOW

/-- The canonical words of length `L` whose symbols below `m` are already known. -/
def genAux : ℕ → ℕ → List (List ℕ)
  | _, 0 => [[]]
  | m, L + 1 => (List.range (m + 1)).flatMap
      (fun x => (genAux (if x < m then m else m + 1) L).map (x :: ·))

/-- All lists of `r` types. -/
def allTypes : ℕ → List (List Ty)
  | 0 => [[]]
  | r + 1 => (allTypes r).flatMap (fun l => [.P :: l, .N :: l, .one :: l])

/-- The type of label `c` given by a list. -/
def tfun (tl : List Ty) : ℕ → Ty := fun c => tl.getD c .one

/-- Boolean test for DOWs. -/
def isDOWB (σ : List ℕ) : Bool := σ.all (fun a => σ.count a == 2)

/-- The valid canonical typed skeletons with `r` chains that have index two. -/
def fams (r : ℕ) : List (List ℕ × List Ty) :=
  ((genAux 0 (2 * r)).filter isDOWB).flatMap (fun σ =>
    ((allTypes r).filter (fun tl => validB σ (tfun tl) && pi2B σ (tfun tl))).map (σ, ·))

/-- All of them: index two needs at least two and at most four chains. -/
@[irreducible] def famsAll : List (List ℕ × List Ty) := fams 2 ++ fams 3 ++ fams 4

theorem mem_genAux : ∀ (L m : ℕ) (σ : List ℕ),
    σ ∈ genAux m L ↔ σ.length = L ∧ canonAux m σ = true
  | 0, m, σ => by cases σ <;> simp [genAux, canonAux]
  | L + 1, m, σ => by
    simp only [genAux, List.mem_flatMap, List.mem_range, List.mem_map, mem_genAux L]
    constructor
    · rintro ⟨x, hx, τ, ⟨h1, h2⟩, rfl⟩
      refine ⟨by simp [h1], ?_⟩
      unfold canonAux
      split_ifs at h2 ⊢ <;> first | exact h2 | omega
    · intro ⟨h1, h2⟩
      cases σ with
      | nil => simp at h1
      | cons x τ =>
        unfold canonAux at h2
        split_ifs at h2 with c1 c2
        · exact ⟨x, by omega, τ, ⟨by simpa using h1, by rw [ite_eq_left c1]; exact h2⟩, rfl⟩
        · exact ⟨x, by omega, τ, ⟨by simpa using h1, by rw [ite_eq_right (by omega)]; exact c2 ▸ h2⟩,
            rfl⟩

theorem mem_allTypes : ∀ (r : ℕ) (tl : List Ty), tl ∈ allTypes r ↔ tl.length = r
  | 0, tl => by cases tl <;> simp [allTypes]
  | r + 1, tl => by
    simp only [allTypes, List.mem_flatMap, mem_allTypes r, List.mem_cons, List.not_mem_nil,
      or_false]
    constructor
    · rintro ⟨l, hl, rfl | rfl | rfl⟩ <;> simp [hl]
    · intro h
      cases tl with
      | nil => simp at h
      | cons ty l => exact ⟨l, by simpa using h, by cases ty <;> simp⟩

theorem isDOWB_iff (σ : List ℕ) : isDOWB σ = true ↔ IsDOW σ := by
  simp [isDOWB, IsDOW]

theorem mem_fams (r : ℕ) (σ : List ℕ) (tl : List Ty) :
    (σ, tl) ∈ fams r ↔ σ.length = 2 * r ∧ IsCanon σ ∧ IsDOW σ ∧ tl.length = r ∧
      validB σ (tfun tl) = true ∧ pi2B σ (tfun tl) = true := by
  simp only [fams, List.mem_flatMap, List.mem_filter, mem_genAux, isDOWB_iff, List.mem_map,
    mem_allTypes, Bool.and_eq_true, Prod.mk.injEq, IsCanon]
  constructor
  · rintro ⟨σ', ⟨⟨h1, h2⟩, h3⟩, tl', ⟨h4, h5, h6⟩, rfl, rfl⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨σ, ⟨⟨h1, h2⟩, h3⟩, tl, ⟨h4, h5, h6⟩, rfl, rfl⟩

/-- The numbers of skeletons by `(r, s)`, as a list. -/
def famsKeys : List (ℕ × ℕ) :=
  List.replicate 10 (2, 0) ++ List.replicate 8 (2, 1) ++ List.replicate 1 (2, 2) ++
  List.replicate 28 (3, 0) ++ List.replicate 56 (3, 1) ++ List.replicate 32 (3, 2) ++
  List.replicate 4 (3, 3) ++
  List.replicate 14 (4, 0) ++ List.replicate 44 (4, 1) ++ List.replicate 50 (4, 2) ++
  List.replicate 24 (4, 3) ++ List.replicate 4 (4, 4)

set_option maxRecDepth 100000 in
/-- **The finite check**, by the kernel. -/
theorem famsAll_check : famsAll.Nodup ∧
    (famsAll.map (fun p => (p.2.length, p.2.count .one))).Perm famsKeys := by
  decide +kernel

end DOW
