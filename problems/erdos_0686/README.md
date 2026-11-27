# Erdős #686

Can every integer N ≥ 2 be written as ∏_{i≤k} (m+i) / ∏_{i≤k} (n+i) with k ≥ 2 and m ≥ n + k? Even N = 4 is open. The searches here are for square N.

**Status: explored.** No representation of 4, 25 or 49 was found in the searched range.

## What was tried

- N = 4, 25, 49: no solution with 4 ≤ k ≤ 120 and n ≤ 2·10⁷.
- N = 4, 9, 25: with 2 ≤ k ≤ 60 and n ≤ 3·10⁶ the only solution is the known 9 = (26·27·28) / (12·13·14).
- For k = 4, the identity (x+1)(x+2)(x+3)(x+4) = (x² + 5x + 5)² − 1 reduces the case to X² − N·Y² = 1 − N. For N = t² this leaves only finitely many small solutions. For N = 4 it leaves none.

## Scripts

`scripts/search.c` takes N, the range K1 to K2 of k, and NMAX. For each k it sweeps n ≤ NMAX with two pointers on logarithms, then checks candidates exactly modulo three large primes. It prints `N k n m` for each solution found.

```bash
cc -O2 -o search scripts/search.c && ./search 4 4 120 20000000
```
