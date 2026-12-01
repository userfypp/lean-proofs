module

public import problems.rivera_kth_roots.lean.core
public import Mathlib.GroupTheory.Perm.Centralizer

/-!
# The recurrence of `T_k`

`T k c` is the signed number of solutions of `π ^ k = 1` in `Equiv.Perm (Fin c)`. Grouping
permutations by cycle type and using Mathlib's count of permutations with a given cycle type,
`T k c / c! = Σ_m sgn m / z_c(m)`, the sum running over the cycle types `m` whose parts divide `k`.
Removing one part `n` of `m` gives the recurrence `c F_c = Σ_{n ∣ k, n ≤ c} (-1)^(n+1) F_{c-n}`,
that is, `θ F = G_k F`.
-/

@[expose] public section

namespace RiveraKthRoots

open PowerSeries Finset Equiv Nat

/-- `T_k(c)`: the signed number of solutions of `π ^ k = 1` in `S_c`. -/
def T (k c : ℕ) : ℤ := ∑ σ : Perm (Fin c) with σ ^ k = 1, (Perm.sign σ : ℤ)

/-- The cycle types of permutations of `Fin c` whose parts divide `k`. -/
def CT (k c : ℕ) : Finset (Multiset ℕ) :=
  ((univ : Finset (Perm (Fin c))).image Perm.cycleType).filter fun m => ∀ a ∈ m, a ∣ k

theorem mem_CT {k c : ℕ} {m : Multiset ℕ} :
    m ∈ CT k c ↔ m.sum ≤ c ∧ (∀ a ∈ m, 2 ≤ a) ∧ ∀ a ∈ m, a ∣ k := by
  simp only [CT, mem_filter, mem_image, mem_univ, true_and]
  rw [Perm.exists_with_cycleType_iff, Fintype.card_fin, and_assoc]

/-- The sign of a permutation with cycle type `m`. -/
def sgn (m : Multiset ℕ) : ℚ := (-1) ^ (m.sum + Multiset.card m)

/-- The order of the centralizer of a permutation of `Fin c` with cycle type `m`. -/
def den (c : ℕ) (m : Multiset ℕ) : ℕ :=
  (c - m.sum)! * m.prod * ∏ n ∈ m.toFinset, (m.count n)!

theorem den_ne_zero {c : ℕ} {m : Multiset ℕ} (hm : ∀ a ∈ m, 2 ≤ a) : (den c m : ℚ) ≠ 0 := by
  have : m.prod ≠ 0 := Multiset.prod_ne_zero fun h => by have := hm 0 h; omega
  unfold den
  have := Finset.prod_ne_zero_iff.2 fun n (_ : n ∈ m.toFinset) => (m.count n).factorial_ne_zero
  exact_mod_cast mul_ne_zero (mul_ne_zero (factorial_ne_zero _) ‹_›) this

/-- `F_c = T_k(c) / c!` as a sum over cycle types. -/
noncomputable def Fq (k c : ℕ) : ℚ := ∑ m ∈ CT k c, sgn m / den c m

theorem T_div_factorial (k c : ℕ) : (T k c : ℚ) / c ! = Fq k c := by
  classical
  have hpow : ∀ σ : Perm (Fin c), σ ^ k = 1 ↔ ∀ a ∈ σ.cycleType, a ∣ k := fun σ => by
    rw [← orderOf_dvd_iff_pow_eq_one, ← Perm.lcm_cycleType, Multiset.lcm_dvd]
  set w : Multiset ℕ → ℚ := fun m => if ∀ a ∈ m, a ∣ k then sgn m else 0 with hw
  have h1 : (T k c : ℚ) = ∑ σ : Perm (Fin c), w σ.cycleType := by
    rw [T, sum_filter]
    push_cast
    refine sum_congr rfl fun σ _ => ?_
    simp only [hw, hpow σ]
    split_ifs
    · rw [Perm.sign_of_cycleType, sgn]; push_cast; ring
    · rfl
  rw [h1, Finset.sum_comp, div_eq_mul_inv, Finset.sum_mul, Fq, CT, sum_filter]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨σ, -, rfl⟩ := mem_image.1 hm
  have hct := (Perm.exists_with_cycleType_iff (α := Fin c)).1 ⟨σ, rfl⟩
  have hcard := Perm.card_of_cycleType_mul_eq (Fin c) σ.cycleType
  split_ifs at hcard
  simp only [Fintype.card_fin] at hcard
  have hden := den_ne_zero (c := c) hct.2
  simp only [hw]
  split_ifs
  · rw [nsmul_eq_mul, ← div_eq_mul_inv, div_eq_div_iff (by positivity) hden]
    rw [← hcard]
    simp only [den]
    push_cast
    ring
  · simp

/-- The pieces of `den` after removing one part `n` from a cycle type. -/
theorem prod_count_cons (n : ℕ) (m : Multiset ℕ) :
    ∏ x ∈ (n ::ₘ m).toFinset, ((n ::ₘ m).count x)! =
      (m.count n + 1) * ∏ x ∈ m.toFinset, (m.count x)! := by
  classical
  by_cases hn : n ∈ m
  · have hts : (n ::ₘ m).toFinset = m.toFinset := by
      ext x; simp only [Multiset.mem_toFinset, Multiset.mem_cons]
      constructor
      · rintro (rfl | h) <;> assumption
      · exact Or.inr
    rw [hts, ← mul_prod_erase _ _ (Multiset.mem_toFinset.2 hn),
      ← mul_prod_erase _ (fun x => (m.count x)!) (Multiset.mem_toFinset.2 hn)]
    rw [Multiset.count_cons_self, factorial_succ, mul_assoc]
    congr 2
    refine prod_congr rfl fun x hx => ?_
    rw [Multiset.count_cons_of_ne (ne_of_mem_erase hx)]
  · have hcount : m.count n = 0 := Multiset.count_eq_zero.2 hn
    rw [Multiset.toFinset_cons, prod_insert (by simpa using hn), hcount,
      Multiset.count_cons_self, hcount]
    simp only [zero_add, factorial_one, one_mul]
    refine prod_congr rfl fun x hx => ?_
    rw [Multiset.count_cons_of_ne]
    rintro rfl; exact hn (Multiset.mem_toFinset.1 hx)

theorem remove_part {C n : ℕ} {m : Multiset ℕ} (hn2 : 2 ≤ n) (hm : ∀ a ∈ m, 2 ≤ a) :
    ((n ::ₘ m).count n * n : ℚ) * (sgn (n ::ₘ m) / den C (n ::ₘ m)) =
      (-1) ^ (n + 1) * (sgn m / den (C - n) m) := by
  have hden := den_ne_zero (c := C - n) hm
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hc : ((m.count n : ℕ) : ℚ) + 1 ≠ 0 := by positivity
  unfold den at hden ⊢
  rw [prod_count_cons, sgn, sgn, Multiset.count_cons_self, Multiset.sum_cons,
    Multiset.card_cons, Multiset.prod_cons, show C - (n + m.sum) = C - n - m.sum by omega]
  push_cast at hden ⊢
  field_simp
  ring

theorem remove_one {C : ℕ} {m : Multiset ℕ} (hm : ∀ a ∈ m, 2 ≤ a) (_hsum : m.sum ≤ C + 1) :
    ((C + 1 - m.sum : ℕ) : ℚ) / den (C + 1) m =
      if m.sum ≤ C then 1 / (den C m : ℚ) else 0 := by
  split_ifs with h
  · have h1 := den_ne_zero (c := C) hm
    unfold den at h1 ⊢
    rw [show C + 1 - m.sum = (C - m.sum) + 1 by omega, factorial_succ]
    push_cast at h1 ⊢
    field_simp
  · rw [show C + 1 - m.sum = 0 by omega]; simp

theorem T_zero (k : ℕ) : T k 0 = 1 := by
  simp [T, Finset.filter_singleton]

theorem Fq_succ (k c : ℕ) :
    ((c + 1 : ℕ) : ℚ) * Fq k (c + 1) =
      ∑ i ∈ range (c + 2), (if 0 < i ∧ i ∣ k then (-1) ^ (i + 1) else 0) * Fq k (c + 1 - i) := by
  classical
  set C := c + 1 with hC
  -- split `C = (C - Σ m) + Σ_n n · count n m`
  have hsplit : ∀ m ∈ CT k C, (C : ℚ) * (sgn m / den C m) =
      sgn m * (((C - m.sum : ℕ) : ℚ) / den C m) +
      ∑ n ∈ Ico 2 (C + 1), if n ∈ m then ((m.count n * n : ℚ) * (sgn m / den C m)) else 0 := by
    intro m hm
    obtain ⟨hs, h2, -⟩ := mem_CT.1 hm
    have hfil : (Ico 2 (C + 1)).filter (fun n => n ∈ m) = m.toFinset := by
      ext x
      simp only [mem_filter, Multiset.mem_toFinset, mem_Ico]
      refine ⟨fun h => h.2, fun h => ⟨⟨h2 x h, ?_⟩, h⟩⟩
      have := Multiset.le_sum_of_mem h
      omega
    have hsumc : ∑ n ∈ m.toFinset, (m.count n * n : ℚ) = m.sum := by
      have := Finset.sum_multiset_count m
      simp only [smul_eq_mul] at this
      exact_mod_cast this.symm
    rw [← sum_filter, hfil, ← Finset.sum_mul, hsumc, Nat.cast_sub hs]
    ring
  have part1 : ∑ m ∈ CT k C, sgn m * (((C - m.sum : ℕ) : ℚ) / den C m) = Fq k c := by
    have hfil : (CT k C).filter (fun m => m.sum ≤ c) = CT k c := by
      ext m
      simp only [mem_filter, mem_CT]
      constructor
      · rintro ⟨⟨-, h2, h3⟩, h⟩; exact ⟨h, h2, h3⟩
      · rintro ⟨h, h2, h3⟩; exact ⟨⟨by omega, h2, h3⟩, h⟩
    rw [Fq, ← hfil, sum_filter]
    refine sum_congr rfl fun m hm => ?_
    obtain ⟨hs, h2, -⟩ := mem_CT.1 hm
    rw [remove_one (C := c) h2 hs]
    split_ifs <;> simp [div_eq_mul_inv]
  have part2 : ∀ n ∈ Ico 2 (C + 1),
      ∑ m ∈ CT k C, (if n ∈ m then ((m.count n * n : ℚ) * (sgn m / den C m)) else 0) =
        if n ∣ k then (-1) ^ (n + 1) * Fq k (C - n) else 0 := by
    intro n hn
    obtain ⟨hn2, hnC⟩ := mem_Ico.1 hn
    split_ifs with hnk
    · rw [← sum_filter, Fq, mul_sum]
      refine sum_nbij' (fun m => m.erase n) (fun m => n ::ₘ m) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        obtain ⟨hm1, hm2⟩ := mem_filter.1 hm
        obtain ⟨hs, h2, hd⟩ := mem_CT.1 hm1
        have := Multiset.sum_erase hm2
        exact mem_CT.2 ⟨by omega, fun a ha => h2 a (Multiset.mem_of_mem_erase ha),
          fun a ha => hd a (Multiset.mem_of_mem_erase ha)⟩
      · intro m hm
        obtain ⟨hs, h2, hd⟩ := mem_CT.1 hm
        refine mem_filter.2 ⟨mem_CT.2 ⟨?_, ?_, ?_⟩, Multiset.mem_cons_self _ _⟩
        · rw [Multiset.sum_cons]; omega
        · intro a ha
          rcases Multiset.mem_cons.1 ha with rfl | ha
          · exact hn2
          · exact h2 a ha
        · intro a ha
          rcases Multiset.mem_cons.1 ha with rfl | ha
          · exact hnk
          · exact hd a ha
      · intro m hm
        exact Multiset.cons_erase (mem_filter.1 hm).2
      · intro m _
        exact Multiset.erase_cons_head n m
      · intro m hm
        obtain ⟨hm1, hm2⟩ := mem_filter.1 hm
        obtain ⟨-, h2, -⟩ := mem_CT.1 hm1
        conv_lhs => rw [← Multiset.cons_erase hm2]
        exact remove_part hn2 fun a ha => h2 a (Multiset.mem_of_mem_erase ha)
    · refine sum_eq_zero fun m hm => ?_
      simp only [ite_eq_right_iff]
      intro hnm
      exact (hnk ((mem_CT.1 hm).2.2 n hnm)).elim
  calc ((C : ℕ) : ℚ) * Fq k C
      = ∑ m ∈ CT k C, (C : ℚ) * (sgn m / den C m) := by rw [Fq, mul_sum]
    _ = ∑ m ∈ CT k C, sgn m * (((C - m.sum : ℕ) : ℚ) / den C m) +
        ∑ n ∈ Ico 2 (C + 1), ∑ m ∈ CT k C,
          (if n ∈ m then ((m.count n * n : ℚ) * (sgn m / den C m)) else 0) := by
      rw [sum_comm (s := Ico 2 (C + 1)), ← sum_add_distrib]
      exact sum_congr rfl hsplit
    _ = Fq k c + ∑ n ∈ Ico 2 (C + 1), (if n ∣ k then (-1) ^ (n + 1) * Fq k (C - n) else 0) := by
      rw [part1, sum_congr rfl part2]
    _ = _ := by
      rw [sum_range_succ', sum_range_succ', sum_Ico_eq_sum_range, show C + 1 - 2 = c by omega]
      simp only [lt_self_iff_false, false_and, ↓reduceIte, zero_mul, add_zero, zero_lt_one,
        one_dvd, and_self, zero_add, show C - 1 = c by omega]
      norm_num
      rw [add_comm]
      refine congrArg₂ _ (sum_congr rfl fun i _ => ?_) rfl
      rw [show 2 + i = i + 1 + 1 by omega]

/-- The generating function of `T_k` satisfies `θ F = G_k F`. -/
theorem theta_F (k : ℕ) :
    theta (mk fun c => (T k c : ℚ) / c !) = Gdiv k * mk fun c => (T k c : ℚ) / c ! := by
  ext n
  rw [coeff_theta, coeff_mk, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_mk, T_div_factorial, Gdiv]
  rcases n with _ | c
  · simp
  · rw [Fq_succ]

end RiveraKthRoots

end
