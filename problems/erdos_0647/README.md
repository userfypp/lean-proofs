# Erdős #647

Is there an n > 24 with max_{m<n} (m + τ(m)) ≤ n + 2?

**Status: explored.** No example up to 10⁹.

## What was tried

A segmented sieve for τ, run for n ≤ 10⁹, finds only n = 2, 3, 4, 5, 6, 8, 10, 12, 24.

Near misses (max − n ≤ 6) die out early: the last one is n = 1078. The answer is very likely no.

A proof of "no" would need, for each n, a nearby m with τ(m) ≥ n − m + 3. Congruences are not enough: with n ≡ 0 (mod M) and Dickson's conjecture, the numbers n − j can have only τ = 2τ(j) ≤ j + 2 for bounded j. The large cofactors would have to be controlled, and that was not achieved.

## Scripts

`scripts/search.c` takes the bound N and prints every n < N with max_{m<n} (m + τ(m)) ≤ n + 6, as `n=... R=...` where R is the maximum. The n with R ≤ n + 2 are the actual solutions.

```bash
cc -O2 -o search scripts/search.c && ./search 1000000000
```
