# Erdős #488

Let A be a finite set and B the set of its multiples. Does |B ∩ [1, m]| / m < 2 · |B ∩ [1, n]| / n hold for all m > n ≥ max A?

**Status: explored.** No counterexample was found, and single-element sets come closest.

## What was tried

- The extreme case is A = {a} with n = 2a − 1: the ratio is (2a−1)/a → 2, without reaching 2.
- Exhaustive search over the primitive sets A ⊆ [2, 18] with 2 to 5 elements, plus hill climbing with elements below 60: no set with several elements beats the single-element ones. The best is {17, 18}, with ratio 1.884.

Two proof ideas fail:

1. Decomposing by the smallest generator gives sifted sets whose local ratio exceeds 2. For example, the integers coprime to 6 have density 3/7 up to 7 but only 1/x up to x < 5, a ratio that tends to 15/7.
2. Using the largest divisor in B ∩ [1, n] overcounts by an amount of order log log n.

## Scripts

`scripts/search.py` is the hill-climbing search. SEED seeds the random generator, L bounds the elements of A (they are drawn from [2, L)), and ITERS is the number of restarts. Each improvement prints the ratio, the set A and the n where it is attained.

```bash
python3 scripts/search.py 1 60 200
```
