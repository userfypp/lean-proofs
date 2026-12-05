"""SAT check of Shankar's Conjecture 4.1 (arXiv:2607.23117) for small n.

Words of length 2n with n ones are the NE lattice paths (0,0) -> (n,n). B(x,y) is the number of
common edges mod 2. The script asks CaDiCaL for a set of 2^n words, pairwise B = 0, that is none
of the C_n families F_M (M a noncrossing perfect matching of [2n], F_M = words with w_a != w_b on
every arc). UNSAT means every extremal family is some F_M.

Usage: python3 sat_extremal.py n [--wrong]
  --wrong  forbids only the first half of the F_M, so the solver must find a family (SAT).
Needs python-sat (pip install python-sat).
Expected: n = 1..5 UNSAT (n = 5 takes about 10 s); with --wrong, SAT for n >= 2.
"""
import itertools
import sys
from pysat.card import CardEnc, EncType
from pysat.formula import CNF
from pysat.solvers import Solver


def B(x, y):
    hx = hy = c = 0
    for a, b in zip(x, y):
        if hx == hy and a == b:
            c += 1
        hx += a
        hy += b
    return c & 1


def ncm(pos):
    if not pos:
        yield []
        return
    a = pos[0]
    for k in range(1, len(pos), 2):
        for L in ncm(pos[1:k]):
            for R in ncm(pos[k + 1:]):
                yield [(a, pos[k])] + L + R


n = int(sys.argv[1])
wrong = '--wrong' in sys.argv
W = [w for w in itertools.product((0, 1), repeat=2 * n) if sum(w) == n]
idx = {w: i + 1 for i, w in enumerate(W)}
cnf = CNF()
for i in range(len(W)):
    for j in range(i + 1, len(W)):
        if B(W[i], W[j]):
            cnf.append([-(i + 1), -(j + 1)])
Ms = list(ncm(list(range(2 * n))))
if wrong:
    Ms = Ms[: len(Ms) // 2]
for M in Ms:
    fam = [w for w in W if all(w[a] != w[b] for a, b in M)]
    assert len(fam) == 2 ** n
    cnf.append([-idx[w] for w in fam])
card = CardEnc.atleast(lits=list(range(1, len(W) + 1)), bound=2 ** n, top_id=len(W), encoding=EncType.seqcounter)
cnf.extend(card.clauses)
with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
    if s.solve():
        fam = [w for w in W if idx[w] in set(l for l in s.get_model() if l > 0)]
        print('n =', n, 'SAT: a family outside the forbidden F_M, size', len(fam))
    else:
        print('n =', n, 'UNSAT: every family of size 2^n is some F_M')
