"""The finite part of the proof: which chain skeletons give pattern recurrence index 2.

A DOW of size n is a perfect matching of the positions 1..2n. It splits uniquely into maximal
chains of chords, each parallel (P), nested (N) or a single chord (1). Contracting each chain to
one chord gives the skeleton sigma, a matching on r chords. By Lemmas 2-5 of the paper:

* a DOW has index 2 iff it is not a single chain and removing some maximal chain leaves a single
  chain; then r <= 4;
* whether a skeleton with given types is valid, and whether it has index 2, does not depend on
  the chain lengths.

This script enumerates every skeleton with r <= 5 chords and every type vector, decides both
questions on the expansion with lengths 2 (or 1 for type 1), checks that lengths 3 give the
same answers, checks the answer against a brute-force computation of the index, and sums the
resulting numbers of compositions.

Usage: python3 families.py
"""
import itertools
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import comb


def canon(w):
    m = {}
    return tuple(m.setdefault(s, len(m) + 1) for s in w)


def chords(w):
    pos = defaultdict(list)
    for i, s in enumerate(w):
        pos[s].append(i)
    return sorted(tuple(v) for v in pos.values())


def chains(w):
    """Maximal chains: (p, q) -> (p+1, q+1) is parallel, (p, q) -> (p+1, q-1) is nested."""
    C = chords(w)
    S, nxt, prv = set(C), {}, set()
    for p, q in C:
        for typ, c in (("P", (p + 1, q + 1)), ("N", (p + 1, q - 1))):
            if c in S:
                nxt[(p, q)] = (c, typ)
                prv.add(c)
    out = []
    for c in C:
        if c in prv:
            continue
        run, typ = [c], "1"
        while run[-1] in nxt:
            c2, typ = nxt[run[-1]]
            run.append(c2)
        out.append((run, typ))
    return out


def skeleton(w):
    """The skeleton word (chains labeled by first endpoint) and the type of each chain."""
    ch = chains(w)
    pts = sorted([(min(c[0] for c in run), i) for i, (run, _) in enumerate(ch)]
                 + [(min(c[1] for c in run), i) for i, (run, _) in enumerate(ch)])
    lab, word = {}, []
    for _, i in pts:
        word.append(lab.setdefault(i, len(lab)))
    types = [None] * len(ch)
    for i, (run, typ) in enumerate(ch):
        types[lab[i]] = typ
    return tuple(word), tuple(types)


def matchings(r):
    out = []

    def rec(word, nxt, open_):
        if len(word) == 2 * r:
            out.append(tuple(word))
            return
        if nxt < r:
            rec(word + [nxt], nxt + 1, open_ + [nxt])
        for s in open_:
            rec(word + [s], nxt, [o for o in open_ if o != s])

    rec([], 0, [])
    return out


def expand(sigma, types, lens):
    """Replace skeleton chord c by a chain of lens[c] chords of type types[c]."""
    syms, out, seen, nxt = {}, [], set(), 1
    for c in sigma:
        if c not in syms:
            syms[c] = list(range(nxt, nxt + lens[c]))
            nxt += lens[c]
        if c in seen and types[c] == "N":
            out += syms[c][::-1]
        else:
            out += syms[c]
        seen.add(c)
    return canon(out)


def criterion(w):
    """Not a single chain, and removing some maximal chain leaves a single nonempty chain."""
    ch = chains(w)
    if len(ch) == 1:
        return False
    for run, _ in ch:
        gone = {w[p] for p, _ in run}
        rest = canon([s for s in w if s not in gone])
        if len(chains(rest)) == 1:
            return True
    return False


def reductions(w):
    L, out = len(w), set()
    for i in range(L):
        for m in range(1, L // 2 + 1):
            if i + m > L:
                break
            a = w[i:i + m]
            if len(set(a)) < m:
                continue
            for j in range(i + m, L - m + 1):
                b = w[j:j + m]
                if b == a or b == a[::-1]:
                    out.add(canon(w[:i] + w[i + m:j] + w[j + m:]))
    return out


@lru_cache(maxsize=None)
def index(w):
    return 0 if not w else 1 + min(index(x) for x in reductions(w))


if __name__ == "__main__":
    F = Counter()
    for r in range(1, 6):
        for sigma in matchings(r):
            for types in itertools.product("PN1", repeat=r):
                lens = [1 if t == "1" else 2 for t in types]
                w = expand(sigma, types, lens)
                valid = skeleton(w) == (sigma, types)
                ok = valid and criterion(w)
                for c in range(r):
                    if types[c] != "1":
                        l3 = list(lens)
                        l3[c] = 3
                        w3 = expand(sigma, types, l3)
                        assert (skeleton(w3) == (sigma, types)) == valid
                        assert (valid and criterion(w3)) == ok
                if valid and len(w) <= 16:
                    assert (index(w) == 2) == ok, (sigma, types)
                if ok:
                    F[(r, types.count("1"))] += 1
    assert all(r <= 4 for r, _ in F)
    print("families with index 2, by (chains r, single chords s):")
    for key in sorted(F):
        print(f"  r={key[0]} s={key[1]}: {F[key]}")
    print("total:", sum(F.values()))

    def a(n):
        total = 0
        for (r, s), c in F.items():
            j = r - s
            if j == 0:
                total += c * (n == r)
            elif n - r - 1 >= 0:
                total += c * comb(n - r - 1, j - 1)
        return total

    print("a(n), n = 2..12:", [a(n) for n in range(2, 13)])
    assert all(a(n) == Fraction(7, 3) * n**3 - 6 * n**2 - Fraction(7, 3) * n + 10
               for n in range(3, 1000))
    print("a(n) = 7n^3/3 - 6n^2 - 7n/3 + 10 for 3 <= n < 1000")
