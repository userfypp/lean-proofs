module

public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Erdős Problem #727, the cases k = 2 and k = 3

Erdős asked whether, for every `k ≥ 2`, there are infinitely many `n` with
`((n + k)!)² ∣ (2n)!` ([erdosproblems.com/727](https://www.erdosproblems.com/727)).

* `Erdos727.erdos_727_k_2` is `erdos_727.variants.k_2` from
  [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/727.lean),
  copied verbatim: infinitely many `n` satisfy `((n + 2)!)² ∣ (2n)!`.
* `Erdos727.K3.erdos_727_k_3` is the case `k = 3` of `erdos_727` from the same file, in the same
  form: infinitely many `n` satisfy `((n + 3)!)² ∣ (2n)!`.
-/

@[expose] public section

namespace Erdos727

open scoped Nat

theorem erdos_727_k_2 :
    letI k := 2
    Set.Infinite {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)} := by
  sorry

end Erdos727

namespace Erdos727.K3

open scoped Nat

theorem erdos_727_k_3 :
    letI k := 3
    Set.Infinite {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)} := by
  sorry

end Erdos727.K3

end
