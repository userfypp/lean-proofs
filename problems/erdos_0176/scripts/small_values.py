#!/usr/bin/env python3
"""Small cases of Erdős #176 by exhaustive search (sanity check of the definitions).

Part 1: N(k,2) for odd k in {3, 5} by depth-first search. f(1..n) is extended one
point at a time, and every k-AP ending at n must have sum +-1. N(k,2) is
1 + the largest n reached. Expected: N(3,2) = 9, N(5,2) = 22 (known values).
Part 2: the lower-bound colouring for primes p in {3,5,7,11,13,17,19}: p-periodic,
+1 on residues 1..(p+1)/2, then the last (p-1)/2 entries of residue class 1 flipped,
on [p(p-1)+1]. Expected: every p-AP has sum +-1, so N(p,2) >= p^2-p+2.
Usage: python3 small_values.py
       python3 small_values.py --wrong   skips the flip in Part 2, which must fail.
"""
import sys

def max_avoiding(k):
    best = 0
    f = [0]  # 1-indexed
    def ok(n):
        for d in range(1, (n - 1) // (k - 1) + 1):
            s = sum(f[n - i * d] for i in range(k))
            if abs(s) >= 2:
                return False
        return True
    def dfs(n):
        nonlocal best
        best = max(best, n - 1)
        for v in (1, -1):
            f.append(v)
            if ok(n):
                dfs(n + 1)
            f.pop()
    dfs(1)
    return best

def construction(p, flip=True):
    N = p * (p - 1) + 1
    f = {x: (1 if 1 <= (x % p if x % p else p) <= (p + 1) // 2 else -1) for x in range(1, N + 1)}
    # residue 1 is 1 <= (p+1)/2, so the class of 1 is positive before flipping
    cls = [x for x in range(1, N + 1) if x % p == 1 % p]
    if flip:
        for x in cls[-(p - 1) // 2:]:
            f[x] = -1
    for d in range(1, N):
        for a in range(1, N - (p - 1) * d + 1):
            if abs(sum(f[a + i * d] for i in range(p))) >= 2:
                return False
    return True

if __name__ == "__main__":
    wrong = "--wrong" in sys.argv[1:]
    if not wrong:
        for k in (3, 5):
            print("N(%d,2) = %d" % (k, max_avoiding(k) + 1))
    for p in (3, 5, 7, 11, 13, 17, 19):
        good = construction(p, flip=not wrong)
        print("p=%2d: colouring of [%d] avoids (p,2): %s" % (p, p * (p - 1) + 1, "ok" if good else "FAIL"))
