#!/usr/bin/env python3
"""Numerical sanity check of the Fourier lemmas in paper.tex (Erdős #176).

For each k it samples theta on a uniform grid of [0, 1/2] (K and the sums are
even and 1-periodic) with 40*k*D points, D = 2k-1, and checks
  Lemma 3:  min K(theta) >= 4k^2/pi^2                      (K = sum_{d<=D} P_0(d theta))
  Lemma 4:  sum_{d<=D} h(d theta) <= 820 K(theta)          (reports the max ratio)
  Lemma 5:  P_j(x) <= (pi^2/4)(k/2)^{2j}(P_0(x)+h(x)), j=1,2,3 (reports max ratio)
  Cor. 6:   sum_d d^{2j} P_j(d theta) <= 2026 k^{4j} K(theta), j=1,2 (reports max ratio)
This is numerical evidence only; the lemmas are proved in the paper.

Usage: python3 fourier_lemmas.py [k ...]        (default: 3 5 7 11 20 31)
       python3 fourier_lemmas.py --wrong [k ...] uses D = k-1 instead of 2k-1;
       then Lemma 3 fails (K vanishes at theta = 1/k).
Expected output: every line ends with "ok"; with --wrong, Lemma 3 reports FAIL.
"""
import sys
import numpy as np

def P(x, k, j):
    i = np.arange(k)
    c = (k - 1) / 2
    b = (i - c) ** j if j > 0 else np.ones(k)
    return np.abs(np.exp(2j * np.pi * np.outer(x, i)) @ b) ** 2

def h(x, k):
    t = np.abs(x - np.round(x))
    out = np.zeros_like(t)
    m = t >= 1 / (2 * k)
    out[m] = 1 / t[m] ** 2
    return out

def check(k, wrong):
    D = k - 1 if wrong else 2 * k - 1
    G = 40 * k * D
    th = (np.arange(G) + 0.5) / (2 * G)
    if wrong:
        th = np.append(th, 1.0 / k)
    K = np.zeros(len(th)); Hs = np.zeros(len(th))
    S = {1: np.zeros(len(th)), 2: np.zeros(len(th))}
    for d in range(1, D + 1):
        x = (d * th) % 1.0
        K += P(x, k, 0); Hs += h(x, k)
        for j in (1, 2):
            S[j] += d ** (2 * j) * P(x, k, j)
    kappa = 4 * k * k / np.pi ** 2
    res = []
    res.append(("Lemma 3 min K/kappa", K.min() / kappa, K.min() >= kappa * (1 - 1e-9)))
    r = (Hs / K).max()
    res.append(("Lemma 4 max sum h/K", r, r <= 820))
    x = (np.arange(1, 100001) - 0.5) / 200000
    for j in (1, 2, 3):
        q = (P(x, k, j) / ((np.pi ** 2 / 4) * (k / 2) ** (2 * j) * (P(x, k, 0) + h(x, k)))).max()
        res.append(("Lemma 5 j=%d max ratio" % j, q, q <= 1 + 1e-9))
    for j in (1, 2):
        q = (S[j] / (2026 * k ** (4 * j) * K)).max()
        res.append(("Cor 6 j=%d max ratio" % j, q, q <= 1))
    for name, val, good in res:
        print("k=%3d D=%3d  %-24s %10.4g  %s" % (k, D, name, val, "ok" if good else "FAIL"))

if __name__ == "__main__":
    args = sys.argv[1:]
    wrong = "--wrong" in args
    ks = [int(a) for a in args if a != "--wrong"] or [3, 5, 7, 11, 20, 31]
    for k in ks:
        check(k, wrong)
