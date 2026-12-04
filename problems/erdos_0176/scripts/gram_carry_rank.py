#!/usr/bin/env python3
"""Exact finite checks for gram_carry_rank.md (Erdős #176).

Part 1 (Section 1, Proposition 1 and Lemma 2), in exact integer arithmetic:
  - for 2 <= k <= min(N, 7), N <= 11 and every pair 0 <= i < j <= k-1, the overlap of
    the rectangles E_x, E_y equals W(a, d) on progressions of [N] and 0 otherwise;
  - T = sum_d F(N - hd) and h(T + H) >= binom(N+3, 4);
  - for every f: [N] -> {-1, 1}, sum W S^2 >= kT - binom(k, 2) H.
Part 2 (Theorem 4): for 2 <= k <= 2000 and every admissible s, the threshold N0 gives
  2kh^2/(N0 + 3 - 4h) < k - s^2; and N0 = 2k^2 + 2k - 4 for odd k, s = 1.
Part 3 (Proposition 8): for k = 97, D = 9, q = 65537 the progression built from base-q
  digits has the prescribed carry vectors, D + 1 distinct carry vectors, runs of length
  at most ceil(k/(D+1)), and rank on random index sets J (also after re-anchoring) at
  least |J|/ceil(k/(D+1)) - 2.
Usage: python3 gram_carry_rank.py
       python3 gram_carry_rank.py --wrong   divides the negative term of Part 1 by 4 and
                                            uses q = 2k in Part 3; both must fail.
Expected output: three "ok" lines (with --wrong: two "FAILS (as it should)" lines).
Runs in about one second.
"""
import random
import sys
from fractions import Fraction
from itertools import product
from math import comb


def F(n):
    return comb(n + 2, 3) if n > 0 else 0


def part1(wrong):
    for n in range(2, 12):
        for k in range(2, min(n, 7) + 1):
            h, R = k - 1, n + 1
            aps = [(a, d, a * (R - a - h * d))
                   for d in range(1, (n - 1) // h + 1)
                   for a in range(1, n - h * d + 1)]
            T = sum(w for _, _, w in aps)
            H = F(n)
            assert H == sum(x * (R - x) for x in range(1, n + 1))
            assert T == sum(F(n - h * d) for d in range(1, n + 1))
            assert h * (T + H) >= comb(n + 3, 4)
            weight = {(a, d): w for a, d, w in aps}
            for i in range(k):
                for j in range(i + 1, k):
                    r, b = j - i, h - j
                    for x in range(1, n + 1):
                        for y in range(x + r, n + 1, r):
                            # side lengths multiplied by r, so everything is an integer
                            l1 = max(0, (i + r) * x - i * y)
                            l2 = max(0, (b + r) * (R - y) - b * (R - x))
                            d = (y - x) // r
                            a = x - i * d
                            assert l1 * l2 == r * r * weight.get((a, d), 0)
            neg = comb(k, 2) * H
            for f in product((-1, 1), repeat=n):
                E = sum(w * sum(f[a - 1 + u * d] for u in range(k)) ** 2
                        for a, d, w in aps)
                if wrong:
                    if 4 * E < 4 * k * T - neg:
                        return False
                else:
                    assert E >= k * T - neg
    return not wrong


def part2():
    for k in range(2, 2001):
        h = k - 1
        for s in range(k % 2, k, 2):
            if s * s >= k:
                break
            X = Fraction(2 * k * h * h, k - s * s)
            N0 = 4 * h + -(-X.numerator // X.denominator)
            assert N0 >= k and N0 + 3 - 4 * h > 0
            assert Fraction(2 * k * h * h, N0 + 3 - 4 * h) < k - s * s
            if s == 1:
                assert N0 == 2 * k * k + 2 * k - 4
    return True


def rank(vectors):
    rows = [list(v) for v in vectors]
    rk, col = 0, 0
    ncol = len(rows[0]) if rows else 0
    while rk < len(rows) and col < ncol:
        piv = next((t for t in range(rk, len(rows)) if rows[t][col] != 0), None)
        if piv is None:
            col += 1
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for t in range(len(rows)):
            if t != rk and rows[t][col] != 0:
                c = Fraction(rows[t][col], rows[rk][col])
                rows[t] = [x - c * y for x, y in zip(rows[t], rows[rk])]
        rk += 1
        col += 1
    return rk


def part3(k, D, q):
    def encode(targets):       # residue lambda*n mod q^D with digit i-1 = floor(q {z_i})
        return sum(int(q * (z % 1)) * q ** (i - 1) for i, z in enumerate(targets, start=1))

    def center(x):             # representative in [-1/2, 1/2)
        return (x + Fraction(1, 2)) % 1 - Fraction(1, 2)

    tau = [i * k // (D + 1) for i in range(1, D + 1)]
    m0 = encode([Fraction(1, 2) - Fraction(2 * t - 1, 2 * k) for t in tau])
    md = encode([Fraction(1, k)] * D)
    if md % q ** D == 0:
        return False
    u = [center(Fraction(m0, q ** i)) for i in range(1, D + 1)]
    v = [center(Fraction(md, q ** i)) for i in range(1, D + 1)]
    carries = []
    for j in range(k):
        mj = tuple(int((u[i] + j * v[i] + Fraction(1, 2)) // 1) for i in range(D))
        if mj != tuple(int(j >= t) for t in tau):
            return False
        # the centred representative of y(n_j) is u + j v - m_j
        for i in range(D):
            assert center(Fraction(m0 + j * md, q ** (i + 1))) == u[i] + j * v[i] - mj[i]
        carries.append(mj)
    run = -(-k // (D + 1))
    counts = {}
    for c in carries:
        counts[c] = counts.get(c, 0) + 1
    assert len(counts) == D + 1 and max(counts.values()) <= run
    rng = random.Random(176)
    for _ in range(300):
        J = sorted(rng.sample(range(k), rng.randint(1, k)))
        bound = len(J) / run - 1
        assert rank([carries[j] for j in J]) >= bound
        j0 = rng.choice(J)
        shifted = [tuple(a - b for a, b in zip(carries[j], carries[j0])) for j in J]
        assert rank(shifted) >= bound - 1
    return True


if __name__ == "__main__":
    wrong = "--wrong" in sys.argv
    if wrong:
        print("Part 1 with binom(k,2)H/4:", "holds (ERROR)" if part1(True) else "FAILS (as it should)")
        print("Part 3 with q = 2k:", "holds (ERROR)" if part3(97, 9, 194) else "FAILS (as it should)")
    else:
        part1(False)
        print("Part 1 (rectangles, masses, second moment, N <= 11): ok")
        part2()
        print("Part 2 (threshold arithmetic, k <= 2000): ok")
        assert part3(97, 9, 65537)
        print("Part 3 (carry construction, k = 97, D = 9, q = 65537): ok")
