module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Basic

/-!
# Double occurrence words and the pattern recurrence index

The definitions of T. Cohen-Rider, M. Riehl and K. Wang Hu, *Pattern recurrence indices of
double occurrence words*, arXiv:2612.00880, Section 2.

* A *double occurrence word* (DOW) is a word in which every symbol that occurs occurs exactly
  twice. Its *size* is the number of distinct symbols.
* A nonempty word `α` is a *repeat pattern* of `w` if `w = u α v α z`, and a *return pattern*
  if `w = u α v αᴿ z`, for some (possibly empty) words `u, v, z`. The *reduction* by such an
  occurrence deletes both blocks and gives `u v z`.
* The *pattern recurrence index* `PI(w)` is the least `t` such that there is a reduction
  sequence `w = w₀ → w₁ → ⋯ → w_t = ε`.
* The alphabet is `ℤ⁺`. Two DOWs are equivalent if one is obtained from the other by a
  permutation of the symbols, and each class is represented by its lexicographically least
  word, the *leximin* DOW.

`Conjecture61` is Conjecture 6.1 of the paper.
-/

@[expose] public section

namespace DOW

variable {α : Type*}

/-- A double occurrence word: every symbol that occurs in `w` occurs exactly twice. -/
def IsDOW [DecidableEq α] (w : List α) : Prop := ∀ a ∈ w, w.count a = 2

/-- The size of a word: the number of distinct symbols. -/
def size [DecidableEq α] (w : List α) : ℕ := w.toFinset.card

/-- `a` is a repeat pattern of `w`: `a` is nonempty and `w = u a v a z`. -/
def IsRepeatPattern (a w : List α) : Prop := a ≠ [] ∧ ∃ u v z, w = u ++ a ++ v ++ a ++ z

/-- `a` is a return pattern of `w`: `a` is nonempty and `w = u a v aᴿ z`. -/
def IsReturnPattern (a w : List α) : Prop := a ≠ [] ∧ ∃ u v z, w = u ++ a ++ v ++ a.reverse ++ z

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

end DOW
