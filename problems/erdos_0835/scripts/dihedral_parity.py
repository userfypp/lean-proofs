"""Checks for Proposition 10.1 and Corollary 10.2 of ../research_notes.md (dihedral symmetries).

Proposition 10.1: let P >= 5 be prime and S an STS(P+2) on Z_P + {a, b} that meets every
Z_P-orbit of 3-sets exactly once and is invariant under an involution s acting as x -> -x
on Z_P. (i) s cannot fix a and b. (ii) If s swaps a and b, then n(n-3) = 0 (mod 4) for
n = (P-1)/2, that is P = 1 or 7 (mod 8). The proof counts the pairs {x, y} of nonzero
residues with exactly one of x, y in {-1, ..., -n}.

This script
  1. decides by exhaustive exact cover (d17_lsqs20.Problem and ./xc) for every prime
     5 <= P <= 19 whether such an S exists, in both cases (i) and (ii), and compares
     with the proposition: (i) never, (ii) exactly for P = 7, 17;
  2. on the solutions found (P = 7, 17), checks the count of the proof term by term:
     n^2 = n + 2 #mixed(M) + (mixed pairs in triangles), with #mixed(M) = n (mod 2) and
     the triangle part = 0 (mod 4);
  3. lists the even k <= 300 with k+1 prime and k = 2, 4 (mod 8), for which Corollary 10.2
     excludes a dihedral group D_{k+1} of symmetries.
As a negative control it checks that the deliberately wrong condition n(n-1) = 0 (mod 4)
disagrees with the exhaustive search.

Run: cc -O2 -o xc xc.c && python3 dihedral_parity.py   (about 20 seconds)
Expected: 'all checks passed'.
"""
from itertools import combinations
from math import isqrt

from d17_lsqs20 import Problem


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def exists(P, swap, keep=False):
    sF = {P: P + 1, P + 1: P} if swap else {P: P, P + 1: P + 1}
    pr = Problem(P, 2, [P, P + 1], sF)
    _, cases = pr.step1()
    sols = []
    for sel in cases:
        ext, _ = pr.extend(sel, 1)
        for s in ext:
            used = pr.keys_of(s)
            rest = [i for i, (_, ks) in enumerate(pr.options) if not any(k in used for k in ks)]
            need = pr.items - used
            from d17_lsqs20 import xc
            keys = [pr.options[i][1] for i in rest]
            if not need <= {k for ks in keys for k in ks}:
                continue
            found, c, _ = xc(sorted(need, key=str), [], keys, dump=True, maxsol=1)
            if c:
                blocks = [b for i in s for b in pr.options[i][0]]
                blocks += [b for j in found[0] for b in pr.options[rest[j]][0]]
                sols.append(blocks)
                if not keep:
                    return True, sols
    return bool(sols), sols


def check_count(P, blocks):
    """Term-by-term check of the counting in the proof of Proposition 10.1 (ii)."""
    n = (P - 1) // 2
    a, b = P, P + 1
    neg = set(range(P - n, P))
    star = [x for x in range(1, P)]
    mixed = lambda e: len(set(e) & neg) == 1
    pairs = [e for B in blocks for e in combinations(B, 2)]
    assert len(pairs) == len(set(pairs)) == (P + 2) * (P + 1) // 2          # an STS
    assert sum(1 for e in combinations(star, 2) if mixed(e)) == n * n
    iso = [B for B in blocks if 0 in B and a not in B]
    assert sorted(tuple(sorted(B)) for B in iso) == sorted(tuple(sorted((0, x, P - x))) for x in range(1, n + 1))
    M = [tuple(x for x in B if x != a) for B in blocks if a in B and b not in B]
    assert sorted(x for e in M for x in e) == star                          # perfect matching
    mM = sum(1 for e in M if mixed(e))
    assert mM % 2 == n % 2
    tri = [B for B in blocks if a not in B and b not in B and 0 not in B]
    mT = sum(1 for B in tri for e in combinations(B, 2) if mixed(e))
    assert mT % 4 == 0
    assert n * n == n + 2 * mM + mT
    return True


if __name__ == '__main__':
    primes = [P for P in range(5, 20) if is_prime(P)]
    for P in primes:
        n = (P - 1) // 2
        e_swap, sols = exists(P, True)
        e_fix, _ = exists(P, False)
        predicted = n * (n - 3) % 4 == 0
        print(f'P = {P:2d} (P mod 8 = {P % 8}): swapped fixed points {"exists" if e_swap else "none"}, '
              f'both fixed {"exists" if e_fix else "none"}; Proposition 10.1 predicts '
              f'{"possible" if predicted else "none"} and none')
        assert e_swap == predicted and not e_fix
        if e_swap:
            assert check_count(P, sols[0])
    # negative control: a wrong parity condition is contradicted by the search
    wrong = {P: ((P - 1) // 2) * ((P - 1) // 2 - 1) % 4 == 0 for P in primes}
    assert any(wrong[P] != exists(P, True)[0] for P in primes)
    ks = [k for k in range(4, 301, 2) if is_prime(k + 1) and k % 8 in (2, 4)]
    print('k <= 300 with k+1 prime and k = 2, 4 (mod 8) (no D_{k+1} symmetry):', ks)
    print('all checks passed')
