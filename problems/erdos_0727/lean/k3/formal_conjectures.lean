module

public import problems.erdos_0727.lean.k3.main

/-!
# The formal-conjectures statement, k = 3

The case `k = 3` of `erdos_727` from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/727.lean),
namely `∀ k ≥ 2, Set.Infinite {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)}`,
proved from `statement`.
-/

@[expose] public section

namespace Erdos727.K3

open scoped Nat

theorem erdos_727_k_3 :
    letI k := 3
    Set.Infinite {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)} :=
  statement

end Erdos727.K3

end
