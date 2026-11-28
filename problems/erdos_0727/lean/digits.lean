module

public import problems.erdos_0727.lean.family
public import problems.erdos_0727.lean.quadratic.digits

/-!
# Lemma 3 of the note: the base-`p` digits of `F(t)` equidistribute

`card_no_carry_le` (equation (22)) is `card_no_carry_le_quad` with `A = 6`, `B = 11`,
`C = 3`. The note requires `p` to divide one of the four factors; all we use is
`p ∤ 12t₀ + 11`, which follows from that for `p ≥ 7`.
-/

@[expose] public section

namespace Erdos727

open Finset

theorem card_no_carry_le (d : ℕ) {ε δ₀ η : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ₀) (hη : 0 < η) :
    ∃ X₀ : ℝ, ∀ X ≥ X₀, ∀ p : ℕ, p.Prime → X ^ δ₀ ≤ p → (p : ℝ) ≤ X ^ (1 / 2 - η) →
      (p : ℝ) ^ (d + 1) ≤ X ^ (2 - η) →
      ∀ t₀ S L : ℕ, ¬ p ∣ 12 * t₀ + 11 → X / (7 * p) ≤ L →
        (((Ico S (S + L)).filter fun s =>
            ∀ j : Fin d, 2 * (F (t₀ + p * s) % p ^ ((j : ℕ) + 2)) < p ^ ((j : ℕ) + 2)).card : ℝ)
          ≤ ((1 / 2) ^ d + ε) * L := by
  obtain ⟨X₀, hX₀⟩ := card_no_carry_le_quad 6 11 3 (by norm_num) d hε hδ₀ hη
  refine ⟨X₀, fun X hX p hp h1 h2 h3 t₀ S L h4 h5 => ?_⟩
  have h4' : ¬ p ∣ 2 * 6 * t₀ + 11 := by
    have : 2 * 6 * t₀ + 11 = 12 * t₀ + 11 := by ring
    rwa [this]
  have := hX₀ X hX p hp h1 h2 h3 t₀ S L h4' h5
  rwa [← F_eq_quad] at this

end Erdos727

end
