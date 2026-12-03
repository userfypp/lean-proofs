#!/usr/bin/env python3
"""Random check of the cut-off estimates in paper.tex (Erdős #176), exact arithmetic.

psi_{r,H} is the distribution function of U_1+...+U_r, U_i uniform on [0, H/r]
(Irwin-Hall), and omega_{r,H,L} the plateau built from it. The script checks
  Lemma 7:  |psi^{(j)}| <= 2^{j-1} (r/H)^j for 1 <= j <= r
  Prop. 8:  |sum_i omega(a+id) f_i - sum_{j<r} omega^{(j)}(t0) d^j/j! sum_i (i-c)^j f_i|
               <= r^r d^r k^{r+1} / (2 r! H^r),   t0 = a + c d, c = (k-1)/2,
on random r <= 6, k <= 12, d <= 2k-1, H, L, a and signs f_i (rational points,
Fraction arithmetic, so no rounding).
Usage: python3 cutoff_check.py [trials]   (default 3000)
       python3 cutoff_check.py --wrong   uses 2^{j-2} in Lemma 7 and expects a failure.
Expected output: two maxima <= 1 and "ok"; with --wrong a maximum > 1 and "FAIL".
"""
import sys, random
from fractions import Fraction as Fr
from math import comb, factorial, perm

def psi_j(t, r, H, j):
    h = Fr(H, r); x = t / h
    if x <= 0:
        return Fr(0)
    if x >= r:
        return Fr(1) if j == 0 else Fr(0)
    s = Fr(0); i = 0
    while i <= x and i <= r:
        if r - j >= 0:
            s += (-1) ** i * comb(r, i) * perm(r, j) * (x - i) ** (r - j)
        i += 1
    return s / factorial(r) / h ** j

def omega_j(x, r, H, L, j):
    if x <= H + L:
        return psi_j(x, r, H, j)
    return (-1) ** j * psi_j(2 * H + L - x, r, H, j)

def main():
    args = sys.argv[1:]
    wrong = "--wrong" in args
    nums = [a for a in args if a != "--wrong"]
    trials = int(nums[0]) if nums else 3000
    random.seed(176)
    worst_der = Fr(0); worst_rem = Fr(0)
    for _ in range(trials):
        r = random.randint(1, 6); k = random.randint(2, 12)
        H = random.randint(3, 60); L = random.randint(0, 20)
        d = random.randint(1, 2 * k - 1)
        a = Fr(random.randint(-k * d * 7 - 14, (2 * H + L) * 7 + 14), 7)
        c = Fr(k - 1, 2)
        f = [random.choice((-1, 1)) for _ in range(k)]
        X = sum(omega_j(a + i * d, r, H, L, 0) * f[i] for i in range(k))
        t0 = a + c * d
        approx = sum(omega_j(t0, r, H, L, j) * Fr(d) ** j / factorial(j)
                     * sum((i - c) ** j * f[i] for i in range(k)) for j in range(0, r))
        bound = Fr(r ** r * d ** r * k ** (r + 1), 2 * factorial(r) * H ** r)
        worst_rem = max(worst_rem, abs(X - approx) / bound)
        t = Fr(random.randint(-7, (2 * H + L) * 7 + 7), 7)
        for j in range(1, r + 1):
            if j == r:  # psi^{(r)} is piecewise constant; sample off the knots
                t = t + Fr(1, 1000003)
            num = abs(omega_j(t, r, H, L, j))
            den = Fr(2) ** (j - 2 if wrong else j - 1) * Fr(r, H) ** j
            worst_der = max(worst_der, num / den)
    print("max |omega^(j)| / (2^(j-%d) (r/H)^j) = %.6f" % (2 if wrong else 1, float(worst_der)))
    print("max |Taylor remainder| / bound           = %.6f" % float(worst_rem))
    print("ok" if worst_der <= 1 and worst_rem <= 1 else "FAIL")

if __name__ == "__main__":
    main()
