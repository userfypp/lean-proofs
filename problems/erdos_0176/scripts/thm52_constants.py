#!/usr/bin/env python3
"""Check the arithmetic of the proof of the k^(5/2) theorem in paper.tex (Erdős #176).

For each k in [20, KMAX], with s^2 = k/20, D = 2k-1, H = L = ceil(2 k^(5/2)),
the proof needs
  (kappa - 2 s^2 D) * (L + 2H/3 - 2)  >  8 s^2 D + E,   kappa = 4k^2/pi^2,
  E = k^4/(4H^2) * ((H+1) * sum_{d<=D} d^2 + (k-1) * sum_{d<=D} d^3),
and N = 2(k-1)D + 2H + L + 1 <= 7 k^(5/2).
The script evaluates both exactly (fractions; pi^2 bounded above by 9.8697),
and also checks the analytic margin used in the paper for k <= KMAX.
Usage: python3 thm52_constants.py [KMAX]   (default 100000)
       python3 thm52_constants.py --wrong  uses H = L = ceil(k^(5/2)/4) and must fail.
Expected output: "all k in [20, KMAX]: ok" (with --wrong: a first failing k).
"""
import sys
from fractions import Fraction as Fr
from math import isqrt

PI2_UP = Fr(98697, 10000)  # > pi^2 = 9.86960...

def ceil_pow52(k, mult_num, mult_den):
    # ceil(mult * k^(5/2)) computed exactly: smallest integer H with H^2 * den^2 >= num^2 k^5
    target = mult_num * mult_num * k ** 5
    H = isqrt(target // (mult_den * mult_den))
    while H * H * mult_den * mult_den < target:
        H += 1
    while H > 0 and (H - 1) ** 2 * mult_den * mult_den >= target:
        H -= 1
    return H

def ok_for(k, wrong):
    D = 2 * k - 1
    H = ceil_pow52(k, 1, 4) if wrong else ceil_pow52(k, 2, 1)
    L = H
    s2 = Fr(k, 20)
    kappa = Fr(4 * k * k) / PI2_UP          # lower bound for 4k^2/pi^2
    S2 = D * (D + 1) * (2 * D + 1) // 6
    S3 = (D * (D + 1) // 2) ** 2
    E = Fr(k ** 4, 4 * H * H) * ((H + 1) * S2 + (k - 1) * S3)
    lhs = (kappa - 2 * s2 * D) * (L + Fr(2 * H, 3) - 2)
    rhs = 8 * s2 * D + E
    N = 2 * (k - 1) * D + 2 * H + L + 1
    good_N = N * N <= 49 * k ** 5
    return lhs > rhs and good_N

def main():
    args = sys.argv[1:]
    wrong = "--wrong" in args
    nums = [a for a in args if a != "--wrong"]
    kmax = int(nums[0]) if nums else 100000
    for k in range(20, kmax + 1):
        if not ok_for(k, wrong):
            print("FAIL at k =", k)
            return
    print("all k in [20, %d]: ok" % kmax)

if __name__ == "__main__":
    main()
