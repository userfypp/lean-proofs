"""Exhaustive check of the rigidity lemma (Lemma O in the README) for r <= R.

For eps, dlt in {0,1}^r with wt(dlt) = wt(eps) - 1, let R be the symmetric difference of the edge
sets of the paths eps0 and dlt1. If |R & E(g)| is even for every g in {0,1}^r whose weight is
neither wt(eps) nor wt(dlt), the lemma says that eps, dlt agree in their first r - 1 letters, or
r is odd and (eps, dlt) = (11(01)^((r-3)/2)0, its complement).

Usage: python3 rigidity_check.py R [--wrong]
  --wrong  also tests g of the excluded weights; then pairs that agree up to r-1 fail too, so
           the printed number of admissible pairs drops to 0 for r >= 2 (sanity check).
Expected for R = 10: every admissible pair is of the two kinds above ("ok" on each line).
"""
import itertools
import sys


def H(x):
    h = [0]
    for a in x:
        h.append(h[-1] + (1 if a else -1))
    return h


def edges(w):
    h = H(w)
    return {(t, h[t], w[t]) for t in range(len(w))}


Rmax = int(sys.argv[1])
wrong = '--wrong' in sys.argv
for r in range(1, Rmax + 1):
    paths = list(itertools.product((0, 1), repeat=r))
    E = {g: edges(g) for g in paths}
    adm, bad = 0, []
    for e in paths:
        for d in paths:
            if sum(d) != sum(e) - 1:
                continue
            R = edges(e + (0,)) ^ edges(d + (1,))
            if all(len(R & E[g]) % 2 == 0 for g in paths
                   if wrong or sum(g) not in (sum(e), sum(d))):
                adm += 1
                j = (r - 3) // 2
                exc = r % 2 == 1 and r >= 3 and e == (1, 1) + (0, 1) * j + (0,) and d == tuple(1 - c for c in e)
                if e[:-1] != d[:-1] and not exc:
                    bad.append((e, d))
    print(r, 'admissible pairs:', adm, 'ok' if not bad else ('COUNTEREXAMPLES %s' % bad[:3]), flush=True)
