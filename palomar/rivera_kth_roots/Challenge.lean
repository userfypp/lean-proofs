module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Rivera's Conjecture 1.4 on kth roots of permutations

L. M. Rivera, *On the parity of kth roots of permutations*, arXiv:2611.38356, Conjecture 1.4.

`T k c` is the signed number of solutions of `π ^ k = 1` in the symmetric group on `c` letters:
`T_k(c) = Σ_{π ∈ S_c, π^k = 1} sgn π`, with `T_k(0) = 1`.

* `rivera_conjecture`: if `T_k(c) = 0` then `c (c - 1) ∣ k`. Rivera conjectures this for even `k`
  and `c ≥ 2`; it is stated here for every `k` and `c`.
* `valuation`: let `k ≥ 1`, `p` prime, `a = v_p(k)` and `q = p^(a+1)`. If `c ≡ 0` or
  `1 (mod q)`, then `T_k(c) ≠ 0` and `v_p(T_k(c)) = v_p(c!) - ⌊c/q⌋ (a+1) - v_p(⌊c/q⌋!)`.
  Here `v_p(n)` is written `n.factorization p`.
-/

@[expose] public section

namespace RiveraKthRoots

open Finset Equiv

/-- `T_k(c)`: the signed number of solutions of `π ^ k = 1` in `S_c`. -/
def T (k c : ℕ) : ℤ := ∑ σ : Perm (Fin c) with σ ^ k = 1, (Perm.sign σ : ℤ)

/-- Rivera's Conjecture 1.4, for every `k` and `c`. -/
theorem rivera_conjecture (k c : ℕ) (h : T k c = 0) : c * (c - 1) ∣ k := by
  sorry

/-- The exact `p`-adic valuation of `T_k(c)` when `c ≡ 0, 1 (mod p^(v_p(k)+1))`. -/
theorem valuation (p : ℕ) [hp : Fact p.Prime] {k c : ℕ} (hk : k ≠ 0)
    (hc : c % p ^ (k.factorization p + 1) = 0 ∨ c % p ^ (k.factorization p + 1) = 1) :
    T k c ≠ 0 ∧ padicValRat p (T k c : ℚ) =
      (c.factorial.factorization p : ℤ) - (c / p ^ (k.factorization p + 1)) *
        (k.factorization p + 1) - ((c / p ^ (k.factorization p + 1)).factorial.factorization p : ℤ) := by
  sorry

end RiveraKthRoots

end
