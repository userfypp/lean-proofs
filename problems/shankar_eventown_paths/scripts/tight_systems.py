"""Enumerate the equality cases ("tight systems") of Shankar's Lemma 2.3 for m <= M.

A system on L(m) = {0,1}^m is a set of disjoint classes, each in one weight level, with
B(x,y) = m mod 2 inside a class (x = y included) and B constant between two classes.
Lemma 2.3 says sum |A|^2 <= 2^m; tight means equality. Every tight system on L(m) gives tight
systems G0, G1 on L(m-1) (the last-letter recursion of the paper), so tight systems are generated
from those of length m-1 and then checked. The result is compared with the matching systems
S(M,U): M a noncrossing partial matching of [m] whose unmatched points U lie under no arc.

Usage: python3 tight_systems.py M [--wrong]
  --wrong  also allows unmatched points under an arc in S(M,U); the comparison must then fail.
Expected (M = 9, a few minutes): counts 1 2 3 6 10 20 35 70 126 = C(m, floor(m/2)), equal to the
matching systems for every m; one-class systems 1, 2, 5, 14 for m = 2, 4, 6, 8 (Catalan numbers).
"""
import itertools
import sys


def B(x, y):
    hx = hy = c = 0
    for a, b in zip(x, y):
        if hx == hy and a == b:
            c += 1
        hx += a
        hy += b
    return c & 1


def okclass(A, m):
    return len({sum(w) for w in A}) == 1 and all(B(x, y) == m % 2 for x in A for y in A)


def cross(A, C):
    return len({B(x, y) for x in A for y in C}) == 1


def ncm(pos):
    if not pos:
        return [[]]
    out, a = [], pos[0]
    for k in range(1, len(pos), 2):
        for L in ncm(pos[1:k]):
            for R in ncm(pos[k + 1:]):
                out.append([(a, pos[k])] + L + R)
    return out


def partial(pos, wrong):
    """(arcs, free) with free points outer; with wrong=True free points may be enclosed."""
    if not pos:
        return [([], [])]
    out, a = [], pos[0]
    for arcs, free in partial(pos[1:], wrong):
        out.append((arcs, [a] + free))
    for k in range(1, len(pos), 2):
        inner_opts = partial(pos[1:k], wrong) if wrong else [(i, []) for i in ncm(pos[1:k])]
        for inner, ifree in inner_opts:
            for arcs, free in partial(pos[k + 1:], wrong):
                out.append(([(a, pos[k])] + inner + arcs, ifree + free))
    return out


def matching_systems(m, wrong):
    res = set()
    W = list(itertools.product((0, 1), repeat=m))
    for arcs, free in partial(list(range(m)), wrong):
        cl = {}
        for w in W:
            if all(w[a] != w[b] for a, b in arcs):
                cl.setdefault(tuple(w[f] for f in free), []).append(w)
        res.add(frozenset(frozenset(v) for v in cl.values()))
    return res


M = int(sys.argv[1])
wrong = '--wrong' in sys.argv
tight = {0: {frozenset([frozenset([()])])}}
for m in range(1, M + 1):
    res = set()
    for T0 in tight[m - 1]:
        for T1 in tight[m - 1]:
            common = sorted(T0 & T1, key=lambda s: sorted(s))
            fixed = [frozenset(w + (0,) for w in X) for X in T0 - T1] + \
                    [frozenset(w + (1,) for w in X) for X in T1 - T0]
            if not all(cross(fixed[i], fixed[j]) for i in range(len(fixed)) for j in range(i + 1, len(fixed))):
                continue

            def rec(rem, cls):
                if not rem:
                    S = frozenset(cls)
                    if sum(len(A) ** 2 for A in S) == 2 ** m:
                        res.add(S)
                    return
                a = rem[0]
                opts = [([frozenset(w + (0,) for w in a), frozenset(w + (1,) for w in a)], rem[1:])]
                for k in range(1, len(rem)):
                    b = rem[k]
                    if len(a) == len(b):
                        for P, Q in ((a, b), (b, a)):
                            opts.append(([frozenset([w + (0,) for w in P] + [w + (1,) for w in Q])],
                                         rem[1:k] + rem[k + 1:]))
                for new, nrem in opts:
                    if not all(okclass(A, m) for A in new):
                        continue
                    if not all(cross(A, C) for A in new for C in cls):
                        continue
                    if len(new) == 2 and not cross(new[0], new[1]):
                        continue
                    rec(nrem, cls + new)
            rec(common, fixed)
    tight[m] = res
    ms = matching_systems(m, wrong)
    print(m, 'tight:', len(res), 'matching:', len(ms), 'equal:', res == ms,
          'one-class:', sum(1 for S in res if len(S) == 1), flush=True)
