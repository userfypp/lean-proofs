module

public import problems.txgraffiti_0003.lean.graph

/-!
# TxGraffiti Conjecture 3 fails in every degree divisible by 3

For every `t ≥ 1`, the graph `G t` on `50 t` vertices is `3t`-regular and

  `μ*(G t) ≤ 15 t < 16 t ≤ i(G t)`.

So the inequality `i(G) ≤ μ*(G)` fails for `Δ`-regular graphs whenever `3 ∣ Δ`. For `Δ ≥ 7`
this separates it from `γ(G) ≤ μ*(G)`, which Gupta (arXiv:2608.22498) proved for every
`Δ ≥ 7`. `t = 1` refutes the statement in formal-conjectures.
-/

@[expose] public section

namespace Txgraffiti3

theorem main (t : ℕ) (ht : 1 ≤ t) :
    (∀ v, (G t).degree v = 3 * t) ∧
      (G t).saturationNumber ≤ 15 * t ∧ 16 * t ≤ (G t).indepDominationNumber :=
  ⟨degree_eq t, saturationNumber_le t, indepDominationNumber_ge t ht⟩

/-- For every positive multiple `Δ` of `3` there is a `Δ`-regular graph with `μ* < i`. -/
theorem exists_regular_counterexample (Δ : ℕ) (hΔ : 3 ∣ Δ) (hpos : 0 < Δ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (H : SimpleGraph V) (_ : DecidableRel H.Adj),
      (∀ v, H.degree v = Δ) ∧ H.saturationNumber < H.indepDominationNumber := by
  obtain ⟨t, rfl⟩ := hΔ
  obtain ⟨h1, h2, h3⟩ := main t (by omega)
  exact ⟨Vtx t, inferInstance, inferInstance, G t, inferInstance, h1, by omega⟩

/-- The statement of TxGraffiti Conjecture 3 in formal-conjectures is false. -/
theorem not_statement : ¬ Statement := by
  intro h
  obtain ⟨h1, h2, h3⟩ := main 1 le_rfl
  have := h (Vtx 1) (G 1) 3 h1 (by omega)
  omega

end Txgraffiti3

end
