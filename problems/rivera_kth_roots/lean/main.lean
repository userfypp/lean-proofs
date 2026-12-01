module

public import problems.rivera_kth_roots.lean.perm
public import problems.rivera_kth_roots.lean.integrality

/-!
# Rivera's Conjecture 1.4

L. M. Rivera, *On the parity of kth roots of permutations*, arXiv:2611.38356, Conjecture 1.4:
if `k` is even, `c ≥ 2` and `T_k(c) = 0`, then `c (c - 1) ∣ k`, where
`T_k(c) = Σ_{π ∈ S_c, π^k = 1} sgn π`.

We prove it for every `k` and `c`, as a consequence of an exact formula for `v_p(T_k(c))`: if
`a = v_p(k)`, `q = p^(a+1)`, `c ≡ 0, 1 (mod q)` and `N = ⌊c/q⌋`, then
`v_p(T_k(c)) = v_p(c!) - N (a+1) - v_p(N!)`.
-/

@[expose] public section

namespace RiveraKthRoots

open Finset

theorem gfun_eq (p : ℕ) (a N : ℕ) :
    gfun p a N = N * (a + 1) + (N.factorial.factorization p : ℤ) := by
  induction N with
  | zero => simp [gfun]
  | succ N ih =>
    rw [gfun, ih, Nat.factorial_succ, Nat.factorization_mul (by omega) N.factorial_ne_zero]
    simp only [Finsupp.coe_add, Pi.add_apply]
    push_cast
    ring

/-- **The valuation formula.** Let `k ≥ 1`, `p` prime, `a = v_p(k)` and `q = p^(a+1)`. If
`c ≡ 0` or `1 (mod q)` and `N = ⌊c/q⌋`, then `T_k(c) ≠ 0` and
`v_p(T_k(c)) = v_p(c!) - N (a+1) - v_p(N!)`. -/
theorem valuation (p : ℕ) [hp : Fact p.Prime] {k c : ℕ} (hk : k ≠ 0)
    (hc : c % p ^ (k.factorization p + 1) = 0 ∨ c % p ^ (k.factorization p + 1) = 1) :
    T k c ≠ 0 ∧ padicValRat p (T k c : ℚ) =
      (c.factorial.factorization p : ℤ) - (c / p ^ (k.factorization p + 1)) *
        (k.factorization p + 1) - ((c / p ^ (k.factorization p + 1)).factorial.factorization p : ℤ) := by
  obtain ⟨h1, h2⟩ := core (p := p) k hk (T k) (T_zero k) (theta_F k) (integrality hk) c hc
  refine ⟨h1, ?_⟩
  have hT : (T k c : ℚ) ≠ 0 := by exact_mod_cast h1
  have hf : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast c.factorial_ne_zero
  rw [padicValRat.div hT hf, padicValRat_natCast, gfun_eq] at h2
  push_cast at h2 ⊢
  linarith

/-- **Rivera's Conjecture 1.4**, for every `k` and `c` (no parity assumption): if
`T_k(c) = 0`, then `c (c - 1) ∣ k`. -/
theorem rivera_conjecture (k c : ℕ) (h : T k c = 0) : c * (c - 1) ∣ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact dvd_zero _
  have hk0 : k ≠ 0 := hk.ne'
  -- `c ≥ 2`, since `T_k(0) = T_k(1) = 1`
  have hc2 : 2 ≤ c := by
    by_contra hc
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hq : 2 ≤ 2 ^ (k.factorization 2 + 1) := by
      have := Nat.one_lt_pow (n := k.factorization 2 + 1) (by omega) Nat.one_lt_two
      omega
    have hmod : c % 2 ^ (k.factorization 2 + 1) = c := Nat.mod_eq_of_lt (by omega)
    exact (valuation 2 hk0 (by omega)).1 h
  have hc0 : c ≠ 0 := by omega
  have hc1 : c - 1 ≠ 0 := by omega
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero hc0 hc1) hk0]
  intro r
  by_cases hr : r.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
  have : Fact r.Prime := ⟨hr⟩
  by_contra hlt
  push Not at hlt
  set a := k.factorization r
  rw [Nat.factorization_mul hc0 hc1, Finsupp.add_apply] at hlt
  -- `r` cannot divide both `c` and `c - 1`
  have hboth : c.factorization r = 0 ∨ (c - 1).factorization r = 0 := by
    by_contra hb
    push Not at hb
    have h1 := Nat.dvd_of_factorization_pos hb.1
    have h2 := Nat.dvd_of_factorization_pos hb.2
    have : r ∣ c - (c - 1) := Nat.dvd_sub h1 h2
    rw [show c - (c - 1) = 1 by omega] at this
    exact hr.one_lt.ne' (Nat.dvd_one.1 this)
  have hq : 2 ≤ r ^ (a + 1) := by
    have := Nat.one_lt_pow (n := a + 1) (by omega) hr.one_lt
    omega
  have hc : c % r ^ (a + 1) = 0 ∨ c % r ^ (a + 1) = 1 := by
    rcases hboth with h0 | h0
    · right
      have hd : r ^ (a + 1) ∣ c - 1 := (hr.pow_dvd_iff_le_factorization hc1).2 (by omega)
      obtain ⟨t, ht⟩ := hd
      rw [show c = r ^ (a + 1) * t + 1 by omega, Nat.add_mod, Nat.mul_mod_right, zero_add,
        Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
    · left
      exact Nat.mod_eq_zero_of_dvd ((hr.pow_dvd_iff_le_factorization hc0).2 (by omega))
  exact (valuation r hk0 hc).1 h

end RiveraKthRoots

end
