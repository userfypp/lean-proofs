module

public import proofs.erdos727.main

/-!
# El enunciado de formal-conjectures

Copia literal de `erdos_727.variants.k_2` de
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/727.lean),
demostrado a partir de `statement`.
-/

@[expose] public section

namespace Proofs.Erdos727

open scoped Nat

theorem erdos_727_k_2 :
    letI k := 2
    Set.Infinite {n : ℕ | (Nat.factorial (n + k)) ^ 2 ∣ Nat.factorial (2 * n)} :=
  statement

end Proofs.Erdos727

end
