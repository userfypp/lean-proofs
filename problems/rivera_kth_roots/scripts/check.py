"""Exact checks for the Rivera kth-roots conjecture (arXiv:2611.38356, Conjecture 1.4).

T_k(c) = sum of sgn(pi) over pi in S_c with pi^k = 1, computed exactly with the recurrence
  T(c) = sum_{l | k, l <= c} (-1)^(l-1) (c-1)!/(c-l)! T(c-l),   T(0) = 1.

Checks:
 1. the valuation formula of the Theorem: for every prime p, a = v_p(k), q = p^(a+1) and
    c = qN + e with e in {0, 1}:  v_p(T_k(c)) = v_p(c!) - N(a+1) - v_p(N!);
 2. Conjecture 1.4 directly: T_k(c) = 0 with k even and c >= 2 implies c(c-1) | k.

Usage: python3 check.py
"""
import random
from math import factorial


def T(k, cmax):
    t = [1] + [0] * cmax
    for c in range(1, cmax + 1):
        s, f = 0, 1
        for l in range(1, c + 1):
            if l > 1:
                f *= c - l + 1  # f = (c-1)!/(c-l)!
            if k % l == 0:
                s += (1 if l % 2 else -1) * f * t[c - l]
        t[c] = s
    return t


def vp(x, p):
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def primes(n):
    return [p for p in range(2, n + 1) if all(p % d for d in range(2, int(p ** 0.5) + 1))]


def check_formula(k, t, cmax):
    n = 0
    for p in primes(cmax):
        a = vp(k, p)
        q = p ** (a + 1)
        N = 1
        while q * N <= cmax:
            for e in (0, 1):
                c = q * N + e
                if c > cmax:
                    continue
                n += 1
                pred = vp(factorial(c), p) - N * (a + 1) - vp(factorial(N), p)
                assert t[c] != 0 and vp(t[c], p) == pred, (k, p, c)
            N += 1
    return n


def main():
    # small values from the paper: T_6(3) = 0, T_12(4) = 0, T_56(8) = 2688
    assert T(6, 3)[3] == 0 and T(12, 4)[4] == 0 and T(56, 8)[8] == 2688
    checks = zeros = 0
    for k in range(2, 721, 2):
        t = T(k, 80)
        checks += check_formula(k, t, 80)
        for c in range(2, 81):
            if t[c] == 0:
                zeros += 1
                assert k % (c * (c - 1)) == 0, (k, c)
    random.seed(2026)
    for _ in range(60):
        k = 2 ** random.randint(1, 7)
        for p in primes(40)[1:]:
            if random.random() < 0.5:
                k *= p ** random.randint(1, 3)
        checks += check_formula(k, T(k, 300), 300)
    print(f"valuation formula: {checks} cases, all correct")
    print(f"zeros of T_k(c) for even k <= 720, 2 <= c <= 80: {zeros}, all with c(c-1) | k")


if __name__ == "__main__":
    main()
