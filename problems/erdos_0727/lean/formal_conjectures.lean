module

public import problems.erdos_0727.lean.main

/-!
# The formal-conjectures statement

Verbatim copy of `erdos_727.variants.k_2` from
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/727.lean),
proved from `statement`.
-/

@[expose] public section

namespace Erdos727

open scoped Nat

theorem erdos_727_k_2 :
    letI k := 2
    Set.Infinite {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)} :=
  statement

end Erdos727

end
