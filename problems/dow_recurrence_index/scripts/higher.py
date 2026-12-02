"""Pattern recurrence index k >= 3: the typed skeletons of index k and the count a(n, k).

By Section 5 of the paper, PI(w) <= k iff w is empty or PI(w - C) <= k - 1 for some maximal
chain C, so PI depends only on the typed skeleton, and a word of index k has at most 3k - 2
chains. Every skeleton of index k arises by inserting one chain into a word of index k - 1.
The insertion can split at most two chains, and giving those chains lengths 2, 3 or 6 realizes
every way of splitting a chain into pieces of length 1 or at least 2. So inserting a chain of
type P, N or 1 at every pair of positions of these expansions reaches every skeleton of index k.

The script generates the skeletons of index 2 and 3, checks that index 2 gives the 275
skeletons of families.py, compares a(n, 3) with Table 1 of Cohen-Rider, Riehl and Wang Hu for
n <= 9, and prints the polynomial a(n, 3) for n >= 5. It first checks the index computed from
the skeleton against the definition for every leximin DOW of size <= 7. It takes about two
minutes on four cores.

Usage: python3 higher.py [K]   (default K = 3)
"""
import itertools
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from math import comb
from multiprocessing import Pool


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




@lru_cache(maxsize=None)
def index_of(sk):
    """PI of the expansion of a typed skeleton, by PI(w) <= k iff PI(w - C) <= k - 1."""
    sigma, types = sk
    if not types:
        return 0
    if len(types) == 1:
        return 1
    w = expand(sigma, types, [1 if t == "1" else 2 for t in types])
    best = None
    for run, _ in chains(w):
        gone = {w[p] for p, _ in run}
        v = 1 + index_of(skeleton(canon([s for s in w if s not in gone])))
        best = v if best is None else min(best, v)
    return best


def inserts(sk):
    """Typed skeletons of all words obtained by inserting one chain into an expansion of sk."""
    sigma, types = sk
    typed = [c for c in range(len(types)) if types[c] != "1"]
    targets = [()] + [(c,) for c in typed] + list(itertools.combinations(typed, 2))
    out = set()
    for tg in targets:
        for ls in itertools.product((2, 3, 6), repeat=len(tg)):
            lens = [1 if t == "1" else 2 for t in types]
            for c, l in zip(tg, ls):
                lens[c] = l
            w = list(expand(sigma, types, lens))
            for ct, cl in (("P", 2), ("N", 2), ("1", 1)):
                a = [10**6 + i for i in range(cl)]
                b = a[::-1] if ct == "N" else a
                for i in range(len(w) + 1):
                    for j in range(i, len(w) + 1):
                        out.add(skeleton(canon(w[:i] + a + w[i:j] + b + w[j:])))
    return out


def generate(K):
    fam = {0: {((), ())}, 1: {((0, 0), (t,)) for t in "PN1"}}
    for k in range(2, K + 1):
        base = sorted(s for kk in range(1, k) for s in fam[kk])
        with Pool() as pool:
            cand = set().union(*pool.map(inserts, base, chunksize=4))
        fam[k] = {s for s in cand if index_of(s) == k}
    return fam


def table(fam_k):
    return Counter((len(t), t.count("1")) for _, t in fam_k)


def count(T, n):
    total = 0
    for (r, s), c in T.items():
        j = r - s
        if j == 0:
            total += c * (n == r)
        elif n - r - 1 >= 0:
            total += c * comb(n - r - 1, j - 1)
    return total


def polynomial(T):
    """Coefficients (constant first) of sum c_{r,s} binom(n - r - 1, r - s - 1) in n."""
    P = [Fraction(0)] * 16
    for (r, s), c in T.items():
        j = r - s
        if j == 0:
            continue
        p = [Fraction(1)]
        for i in range(j - 1):
            q = [Fraction(0)] * (len(p) + 1)
            for d, v in enumerate(p):
                q[d + 1] += v / (i + 1)
                q[d] -= v * Fraction(r + 1 + i, i + 1)
            p = q
        for d, v in enumerate(p):
            P[d] += c * v
    while P and P[-1] == 0:
        P.pop()
    return P


def leximin_dows(n):
    out = []

    def rec(w, nxt, open_):
        if len(w) == 2 * n:
            out.append(tuple(w))
            return
        if nxt <= n:
            rec(w + [nxt], nxt + 1, open_ + [nxt])
        for s in open_:
            rec(w + [s], nxt, [o for o in open_ if o != s])

    rec([], 1, [])
    return out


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
def brute_index(w):
    """The pattern recurrence index, straight from the definition."""
    return 0 if not w else 1 + min(brute_index(x) for x in reductions(w))


TABLE1 = {2: [0, 1, 12, 54, 140, 284, 500, 802, 1204],
          3: [0, 0, 1, 48, 678, 4453, 18128, 55519, 141104]}

if __name__ == "__main__":
    K = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    words = [w for n in range(1, 8) for w in leximin_dows(n)]
    assert all(index_of(skeleton(w)) == brute_index(w) for w in words)
    print(f"index from the skeleton = index from the definition for all {len(words)} "
          "leximin DOWs of size <= 7")
    fam = generate(K)
    assert len(fam[2]) == 275
    for k in range(2, K + 1):
        T = table(fam[k])
        vals = [count(T, n) for n in range(1, 15)]
        print(f"k = {k}: {len(fam[k])} skeletons, with {min(r for r, _ in T)} to "
              f"{max(r for r, _ in T)} chains")
        print("  c(r, s):", sorted(T.items()))
        print("  a(n, k), n = 1..14:", vals)
        if k in TABLE1:
            assert vals[:9] == TABLE1[k], "disagrees with Table 1"
            print("  agrees with Table 1 of the paper for n <= 9")
        P = polynomial(T)
        start = min(n for n in range(1, 60)
                    if all(sum(c * m**d for d, c in enumerate(P)) == count(T, m)
                           for m in range(n, 60)))
        print(f"  for n >= {start}: a(n, {k}) =",
              " + ".join(f"({c})*n^{d}" for d, c in reversed(list(enumerate(P))) if c))
