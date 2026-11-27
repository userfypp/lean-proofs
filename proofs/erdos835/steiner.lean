module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Powerset

/-!
# Erdős #835: sistemas de Steiner

Definición de sistema de Steiner `S(t, K, v)`, transporte por equivalencias y
diseño derivado: `S(t+1, K+1, v+1)` implica `S(t, K, v)`. Iterando, `SteinerExists
(t+j) (t+1+j) (v+j)` implica `SteinerExists t (t+1) v`.
-/

@[expose] public section

namespace Proofs.Erdos835

open Finset

/-- `S` es un sistema de Steiner `S(t, K, ·)`: bloques de tamaño `K` y todo
`t`-subconjunto está en exactamente un bloque. -/
def IsSteiner {α : Type*} (S : Finset (Finset α)) (t K : ℕ) : Prop :=
  (∀ B ∈ S, B.card = K) ∧ ∀ T : Finset α, T.card = t → ∃! B, B ∈ S ∧ T ⊆ B

/-- Existe un sistema de Steiner `S(t, K, v)` sobre `Fin v`. -/
def SteinerExists (t K v : ℕ) : Prop :=
  ∃ S : Finset (Finset (Fin v)), IsSteiner S t K

/-- Transporte de un sistema de Steiner por una equivalencia. -/
theorem IsSteiner.map {α β : Type*} [DecidableEq β] {S : Finset (Finset α)} {t K : ℕ}
    (h : IsSteiner S t K) (e : α ≃ β) :
    IsSteiner (S.image (Finset.map e.toEmbedding)) t K := by
  obtain ⟨hcard, huniq⟩ := h
  refine ⟨?_, ?_⟩
  · intro B' hB'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hB'
    rw [Finset.card_map, hcard B hB]
  · intro T' hT'
    obtain ⟨B, ⟨hB, hsub⟩, hu⟩ :=
      huniq (T'.map e.symm.toEmbedding) (by rw [Finset.card_map, hT'])
    refine ⟨B.map e.toEmbedding, ⟨Finset.mem_image_of_mem _ hB, ?_⟩, ?_⟩
    · intro x hx
      have : e.symm x ∈ B := hsub (Finset.mem_map_of_mem _ hx)
      exact Finset.mem_map.2 ⟨_, this, by simp⟩
    · rintro B2' ⟨hB2', hT'B2'⟩
      obtain ⟨B2, hB2, rfl⟩ := Finset.mem_image.1 hB2'
      have : B2 = B := by
        refine hu B2 ⟨hB2, ?_⟩
        intro y hy
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
        obtain ⟨z, hz, hzx⟩ := Finset.mem_map.1 (hT'B2' hx)
        have : z = e.symm x := by simp [← hzx]
        simpa [this] using hz
      rw [this]

/-- Existencia de un sistema de Steiner sobre cualquier tipo finito de cardinal `v`
da `SteinerExists t K v`. -/
theorem steinerExists_of_equiv {α : Type*} [Fintype α] {S : Finset (Finset α)} {t K v : ℕ}
    (h : IsSteiner S t K) (hv : Fintype.card α = v) : SteinerExists t K v := by
  classical
  exact ⟨_, h.map (Fintype.equivFinOfCardEq hv)⟩

/-- Diseño derivado en un punto `a`. -/
theorem IsSteiner.derived {α : Type*} [DecidableEq α] {S : Finset (Finset α)} {t K : ℕ}
    (h : IsSteiner S (t + 1) (K + 1)) (a : α) :
    IsSteiner ((S.filter (a ∈ ·)).image (fun B => B.subtype (· ≠ a))) t K := by
  obtain ⟨hcard, huniq⟩ := h
  refine ⟨?_, ?_⟩
  · intro B' hB'
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hB'
    obtain ⟨hBS, haB⟩ := Finset.mem_filter.1 hB
    rw [Finset.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem haB, hcard B hBS]
    rfl
  · intro T hT
    have haT : a ∉ T.map (Function.Embedding.subtype _) := by
      simp
    obtain ⟨B, ⟨hB, hsub⟩, hu⟩ := huniq (insert a (T.map (Function.Embedding.subtype _)))
      (by rw [Finset.card_insert_of_notMem haT, Finset.card_map, hT])
    have haB : a ∈ B := hsub (Finset.mem_insert_self _ _)
    refine ⟨B.subtype (· ≠ a), ⟨Finset.mem_image.2 ⟨B, Finset.mem_filter.2 ⟨hB, haB⟩, rfl⟩, ?_⟩, ?_⟩
    · intro x hx
      rw [Finset.mem_subtype]
      exact hsub (Finset.mem_insert_of_mem (Finset.mem_map_of_mem _ hx))
    · rintro B2' ⟨hB2', hTB2'⟩
      obtain ⟨B2, hB2, rfl⟩ := Finset.mem_image.1 hB2'
      obtain ⟨hB2S, haB2⟩ := Finset.mem_filter.1 hB2
      have : B2 = B := by
        refine hu B2 ⟨hB2S, ?_⟩
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact haB2
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
          exact Finset.mem_subtype.1 (hTB2' hy)
      rw [this]

/-- Paso derivado sobre `Fin`. -/
theorem steinerExists_derived {t K v : ℕ} (h : SteinerExists (t + 1) (K + 1) (v + 1)) :
    SteinerExists t K v := by
  classical
  obtain ⟨S, hS⟩ := h
  refine steinerExists_of_equiv (hS.derived (0 : Fin (v + 1))) ?_
  simp [Fintype.card_subtype_compl]

/-- Iteración del diseño derivado. -/
theorem steinerExists_iterate {t v : ℕ} (j : ℕ) (h : SteinerExists (t + j) (t + 1 + j) (v + j)) :
    SteinerExists t (t + 1) v := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    refine ih (steinerExists_derived ?_)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

end Proofs.Erdos835
