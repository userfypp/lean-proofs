# Erdős #203

Is there an m with gcd(m, 6) = 1 such that 2^k · 3^ℓ · m + 1 is not prime for any k, ℓ ≥ 0?

**Status: explored.** A covering by congruences in two dimensions, using powers of 2 and 3, falls short of covering everything.

## What was tried

For a prime p ≥ 5, let G_p = ⟨2, 3⟩ ⊆ (ℤ/p)^× and d_p = |G_p|. Then p divides 2^k · 3^ℓ · m + 1 exactly when (k, ℓ) lies in a coset of a lattice L_p ⊂ ℤ² of index d_p. Equivalently, α_p·k + β_p·ℓ ≡ c_p (mod d_p) for a linear form.

For each M, the sum of 1/d_p was taken over the primes p < 10⁷ for which the orders of 2 and 3 both divide M:

| M | 2520 | 5040 | 55440 | 720720 | 12252240 |
|---|---|---|---|---|---|
| Σ 1/d_p | 0.917 | 1.021 | 1.163 | 1.249 | 1.316 |

In one dimension (Sierpiński numbers) a density slightly above 1 is enough, because the moduli nest. In two dimensions the classes of different primes almost always intersect, since the linear forms are not compatible modulo the gcds. For example:

- p = 5: k + 3ℓ mod 4.
- p = 13: k + 4ℓ mod 12.

The real coverage is therefore closer to 1 − Π(1 − 1/d_p) ≈ 0.7, far from 1. The algebraic factorizations (m = x³, or m = x⁴ with 4y⁴ + 1) add only about 0.2 of density, and they force the use of power residues modulo p, which removes freedom.
