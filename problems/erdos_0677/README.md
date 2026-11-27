# Erdős #677

Let M(n, k) = lcm(n+1, …, n+k). Is M(m, k) ≠ M(n, k) for all m ≥ n + k?

**Status: explored.** No collision was found for 2 ≤ k ≤ 12 and n, m < 2·10⁶.

## What was tried

The search compares prime-power signatures (with a 64-bit hash). There are no collisions with m ≥ n + k for 2 ≤ k ≤ 12 and n, m < 2·10⁶.

If a collision exists, the window of m cannot contain a prime larger than n + k. Its k elements must then all be (n+k)-smooth, which leads to Størmer-type problems.

## Scripts

`scripts/search.c` takes N, the range n < N, and K, the largest k. For each k from 2 to K it prints any collision as `k=... n=... m=...`, followed by the number of collisions found.

```bash
cc -O2 -o search scripts/search.c && ./search 2000000 12
```
