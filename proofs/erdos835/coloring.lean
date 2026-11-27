module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import proofs.erdos835.steiner

/-!
# Erdős #835: cada clase de color es un sistema de Steiner

Si `Property k` se cumple (con `k ≥ 1`), cada clase de color es un sistema de Steiner
`S(k-1, k, 2k)`. Dos `k`-conjuntos distintos contenidos en un `(k+1)`-conjunto tienen
colores distintos; fijados un `(k-1)`-conjunto `U` y un color, los `k+1` conjuntos
`U ∪ {y}` tienen colores distintos, luego uno exacto tiene el color dado.
-/

@[expose] public section

namespace Proofs.Erdos835

open Finset

/-- Propiedad `k` (copiada literalmente de google-deepmind/formal-conjectures). -/
def Property (k : ℕ) : Prop :=
  let K := {s : Finset (Fin (2 * k)) // s.card = k}
  ∃ c : K → Fin (k + 1),
    ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : K | s.val ⊂ A}) = (Finset.univ : Finset (Fin (k+1)))

/-- Extiende el coloreado a todos los subconjuntos (color `0` fuera de los `k`-conjuntos). -/
noncomputable def colExt {k : ℕ} (c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1))
    (s : Finset (Fin (2 * k))) : Fin (k + 1) :=
  open Classical in if h : s.card = k then c ⟨s, h⟩ else 0

/-- Dos `k`-conjuntos distintos dentro de un `(k+1)`-conjunto tienen colores distintos. -/
theorem colExt_ne {k : ℕ}
    {c : {s : Finset (Fin (2 * k)) // s.card = k} → Fin (k + 1)}
    (hc : ∀ A : Finset (Fin (2 * k)), A.card = k + 1 →
      (Finset.image c {s : {s : Finset (Fin (2 * k)) // s.card = k} | s.val ⊂ A}) =
        (Finset.univ : Finset (Fin (k+1))))
    {S T : Finset (Fin (2 * k))} (hS : S.card = k) (hT : T.card = k) (hne : S ≠ T)
    (hU : (S ∪ T).card = k + 1) : colExt c S ≠ colExt c T := by
  classical
  set A := S ∪ T with hA
  set F : Finset {s : Finset (Fin (2 * k)) // s.card = k} :=
    {s | s.val ⊂ A} with hF
  have hFcard : F.card = k + 1 := by
    have h1 : F.map ⟨Subtype.val, Subtype.val_injective⟩ = A.powersetCard k := by
      ext s
      simp only [hF, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_powersetCard]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx.1, x.2⟩
      · rintro ⟨hs, hsc⟩
        refine ⟨⟨s, hsc⟩, ⟨hs, fun h => ?_⟩, rfl⟩
        have h' : A ⊆ s := h
        have := Finset.card_le_card h'
        omega
    have := congrArg Finset.card h1
    rw [Finset.card_map, Finset.card_powersetCard, hU] at this
    simpa using this
  have hinj : Set.InjOn c F := by
    rw [← Finset.card_image_iff, hc A hU, hFcard]
    simp
  intro heq
  have hSA : S ⊂ A := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_left, fun h => ?_⟩
    rw [h] at hS; omega
  have hTA : T ⊂ A := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_union_right, fun h => ?_⟩
    rw [h] at hT; omega
  have mS : (⟨S, hS⟩ : {s : Finset (Fin (2 * k)) // s.card = k}) ∈ F := by simp [hF, hSA]
  have mT : (⟨T, hT⟩ : {s : Finset (Fin (2 * k)) // s.card = k}) ∈ F := by simp [hF, hTA]
  have := hinj (Finset.mem_coe.2 mS) (Finset.mem_coe.2 mT) (by simpa [colExt, hS, hT] using heq)
  exact hne (congrArg Subtype.val this)

/-- Cada clase de color de `Property k` (con `k ≥ 1`) es un sistema de Steiner `S(k-1, k, 2k)`. -/
theorem steiner_of_property_aux {k : ℕ} (hk : 1 ≤ k) (h : Property k) :
    SteinerExists (k - 1) k (2 * k) := by
  classical
  obtain ⟨c, hc⟩ := h
  have hne : ∀ (U : Finset (Fin (2 * k))), U.card = k - 1 → ∀ y y' : Fin (2 * k),
      y ∉ U → y' ∉ U → y ≠ y' → colExt c (insert y U) ≠ colExt c (insert y' U) := by
    intro U hU y y' hy hy' hyy
    have h1 : (insert y U).card = k := by
      rw [Finset.card_insert_of_notMem hy, hU]; omega
    have h2 : (insert y' U).card = k := by
      rw [Finset.card_insert_of_notMem hy', hU]; omega
    refine colExt_ne hc h1 h2 ?_ ?_
    · intro h
      have : y ∈ insert y' U := h ▸ Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 this with h | h
      · exact hyy h
      · exact hy h
    · have : insert y U ∪ insert y' U = insert y (insert y' U) := by
        ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
      rw [this, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hy', hU]
      · omega
      · simp only [Finset.mem_insert, not_or]; exact ⟨hyy, hy⟩
  -- las clases de color
  have key : ∀ (i : Fin (k + 1)),
      IsSteiner (Finset.univ.filter (fun s : Finset (Fin (2 * k)) => s.card = k ∧ colExt c s = i))
        (k - 1) k := by
    intro i
    refine ⟨fun B hB => (Finset.mem_filter.1 hB).2.1, ?_⟩
    intro U hU
    -- cualquier bloque que contiene a U es `insert y U`
    have hblock : ∀ B : Finset (Fin (2 * k)), B.card = k → U ⊆ B →
        ∃ y, y ∉ U ∧ insert y U = B := by
      intro B hB hUB
      exact Finset.exists_eq_insert_iff.2 ⟨hUB, by omega⟩
    have hcompl : (Uᶜ).card = k + 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hU]; omega
    obtain ⟨y, hy, hyi⟩ : ∃ y ∈ Uᶜ, i = colExt c (insert y U) := by
      have := Finset.surj_on_of_inj_on_of_card_le (s := Uᶜ) (t := (Finset.univ : Finset (Fin (k + 1))))
        (fun y _ => colExt c (insert y U)) (fun _ _ => Finset.mem_univ _)
        (fun y y' hy hy' heq => by
          by_contra hyy
          exact hne U hU y y' (Finset.mem_compl.1 hy) (Finset.mem_compl.1 hy') hyy heq)
        (by simp [hcompl]) i (Finset.mem_univ _)
      obtain ⟨y, hy, hh⟩ := this
      exact ⟨y, hy, hh⟩
    have hyU : y ∉ U := Finset.mem_compl.1 hy
    have hycard : (insert y U).card = k := by
      rw [Finset.card_insert_of_notMem hyU, hU]; omega
    refine ⟨insert y U, ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hycard, hyi.symm⟩,
      Finset.subset_insert _ _⟩, ?_⟩
    rintro B ⟨hB, hUB⟩
    obtain ⟨hBc, hBi⟩ := (Finset.mem_filter.1 hB).2
    obtain ⟨z, hzU, rfl⟩ := hblock B hBc hUB
    by_contra hneq
    have hzy : z ≠ y := fun h => hneq (by rw [h])
    exact hne U hU z y hzU hyU hzy (hBi.trans hyi)
  exact ⟨_, key 0⟩

end Proofs.Erdos835
