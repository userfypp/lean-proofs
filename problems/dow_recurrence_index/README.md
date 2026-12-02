# Double occurrence words of pattern recurrence index two

T. Cohen-Rider, M. Riehl and K. Wang Hu, *Pattern recurrence indices of double occurrence words*, [arXiv:2612.00880](https://arxiv.org/abs/2612.00880) (1 December 2026), Conjecture 6.1.

A double occurrence word (DOW) is a word in which every symbol occurs exactly twice; its size is the number of symbols. A repeat reduction turns $u\alpha v\alpha z$ into $uvz$, and a return reduction turns $u\alpha v\alpha^R z$ into $uvz$. The pattern recurrence index $\mathrm{PI}(w)$ is the least number of reductions that empty $w$. A leximin DOW is the representative of a class of DOWs under relabeling whose first occurrences read $1, 2, \dots, n$.

> **Conjecture 6.1.** For every $n \ge 3$, the number of leximin DOWs of size $n$ with pattern recurrence index two is $\frac73 n^3 - 6n^2 - \frac73 n + 10$.

The authors checked it for $3 \le n \le 20$.

**Status: proved, with a written proof and a finite computer check. Not yet in Lean.** [paper.pdf](paper.pdf) has the proof.

## Proof

1. A DOW of size $n$ is a perfect matching of the positions $1, \dots, 2n$. Its chords split uniquely into maximal chains, each parallel, nested or a single chord. Repeat and return patterns are exactly the chains.
2. $\mathrm{PI}(w) = 2$ exactly when $w$ is not a single chain and deleting one maximal chain leaves a single chain. Deleting symbols from a word $\alpha\alpha$ or $\alpha\alpha^R$ leaves a word of the same kind, so the first reduction can always remove a whole maximal chain.
3. Such a word has at most four maximal chains: the deleted chain leaves only two gaps, and each gap joins at most two of the remaining chains.
4. Contract each chain to one chord. Whether the resulting skeleton, with the type of each chain, has index two does not depend on the chain lengths. A finite enumeration finds 275 skeletons with index two, and the count is a sum of binomial coefficients in $n$, which equals the cubic.

## Scripts

```bash
python3 scripts/families.py   # the finite part of the proof, about 1.5 minutes
python3 scripts/check.py 40   # independent checks, about 30 seconds
```

| Script | Checks | Result |
|---|---|---|
| `families.py` | all 238,575 skeletons with at most five chains and their types: validity and index two, invariance under longer chains, and a brute-force index for the 79,651 valid ones of size at most 8 | 275 skeletons with index two, none with five chains; the sum equals the cubic |
| `check.py` | the distribution of the index from the definition for $n \le 7$ (it reproduces Table 1 of the paper), and the count for $n \le 40$ with a generator that inserts one pattern into a single chain | no mismatch |

The generator in `check.py` also confirms the formula for every $n \le 80$.

## Prior work

The conjecture was posed on 1 December 2026. On 2 December 2026 I found no proof on arXiv. Cruz, Ferrari, Jonoska, Nabergall and Saito studied when different insertions give equivalent DOWs ([arXiv:1811.11739](https://arxiv.org/abs/1811.11739)), which is the question the authors suggest for a proof.
