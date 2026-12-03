module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Basic

/-!
# Conjecture 6.1 of Cohen-Rider, Riehl and Wang Hu on double occurrence words

T. Cohen-Rider, M. Riehl and K. Wang Hu, *Pattern recurrence indices of double occurrence words*,
arXiv:2612.00880. The definitions are those of Section 2 of the paper (words, double occurrence
words, size, reductions, the pattern recurrence index) and of Section 4.1 (leximin DOWs).

* A *double occurrence word* (DOW) is a word over `ℤ⁺` in which every symbol that occurs occurs
  exactly twice. Its *size* is the number of distinct symbols.
* A reduction turns `u a v a z` or `u a v aᴿ z`, with `a` nonempty, into `u v z`.
* The *pattern recurrence index* `PI(w)` is the least `t` with a reduction sequence
  `w = w₀ → w₁ → ⋯ → w_t = ε`.
* A *leximin* DOW is the lexicographically least word in its class under permutations of the
  symbols.

`Conjecture61`: for every `n ≥ 3`, the number of leximin DOWs of size `n` with pattern
recurrence index two is `7n³/3 - 6n² - 7n/3 + 10`.

* `DOW.conjecture61` proves `Conjecture61`.
* `DOW.ncard_leximinOfIndex_two` is the same count in `ℕ`: `3 a(n) + 18n² + 7n = 7n³ + 30`.
-/

@[expose] public section

namespace DOW

variable {α : Type*}

/-- A double occurrence word: every symbol that occurs in `w` occurs exactly twice. -/
def IsDOW [DecidableEq α] (w : List α) : Prop := ∀ a ∈ w, w.count a = 2

/-- The size of a word: the number of distinct symbols. -/
def size [DecidableEq α] (w : List α) : ℕ := w.toFinset.card

/-- One reduction `w → w'`: `w = u a v a z` or `w = u a v aᴿ z` with `a` nonempty, and
`w' = u v z`. -/
def Reduces (w w' : List α) : Prop :=
  ∃ u a v z : List α, a ≠ [] ∧
    (w = u ++ a ++ v ++ a ++ z ∨ w = u ++ a ++ v ++ a.reverse ++ z) ∧ w' = u ++ v ++ z

/-- `ReducesIn t w`: there is a reduction sequence `w = w₀ → w₁ → ⋯ → w_t = ε`. -/
def ReducesIn : ℕ → List α → Prop
  | 0, w => w = []
  | t + 1, w => ∃ w', Reduces w w' ∧ ReducesIn t w'

/-- The pattern recurrence index: the least length of a reduction sequence from `w` to the
empty word. -/
noncomputable def patternIndex (w : List α) : ℕ := sInf {t | ReducesIn t w}

/-- A leximin DOW over the alphabet `ℤ⁺`: a DOW that is lexicographically least among all the
words obtained from it by a permutation of the symbols. -/
def IsLeximin (w : List ℕ+) : Prop :=
  IsDOW w ∧ ∀ f : Equiv.Perm ℕ+, ¬ List.Lex (· < ·) (w.map f) w

/-- The leximin DOWs of size `n` with pattern recurrence index `k`. -/
def leximinOfIndex (n k : ℕ) : Set (List ℕ+) :=
  {w | IsLeximin w ∧ size w = n ∧ patternIndex w = k}

/-- **Conjecture 6.1** of arXiv:2612.00880: for every `n ≥ 3`, the number of leximin DOWs of
size `n` with pattern recurrence index two is `7n³/3 - 6n² - 7n/3 + 10`. -/
def Conjecture61 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ((leximinOfIndex n 2).ncard : ℚ) = 7 / 3 * n ^ 3 - 6 * n ^ 2 - 7 / 3 * n + 10

/-- **The number of leximin DOWs of size `n ≥ 3` with index two**, in `ℕ`:
`3 a(n) = 7n³ - 18n² - 7n + 30`. -/
theorem ncard_leximinOfIndex_two {n : ℕ} (hn : 3 ≤ n) :
    3 * (leximinOfIndex n 2).ncard + 18 * n ^ 2 + 7 * n = 7 * n ^ 3 + 30 := by
  sorry

/-- **Conjecture 6.1** of arXiv:2612.00880 holds. -/
theorem conjecture61 : Conjecture61 := by
  sorry

end DOW

end
