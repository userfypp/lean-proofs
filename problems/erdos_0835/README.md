# Erdős #835

Is there a k > 2 for which the k-subsets of {1, …, 2k} can be colored with k+1 colors so that every (k+1)-subset sees all k+1 colors? Equivalently, is χ(J(2k, k)) = k+1 for some k > 2?

It was known to fail for 3 ≤ k ≤ 9, for every odd k, and, by Ma and Tang, whenever k+1 is composite. That leaves k ≥ 10 with k+1 prime.

**Status: partial.** k = 10 and k = 12 are impossible, so χ(J(20, 10)) ≥ 12 and χ(J(24, 12)) ≥ 14.

## Proof

Two k-sets that share k−1 points lie in one (k+1)-set, so they get different colors. Now fix a (k−1)-set U. The k+1 sets U ∪ {y} pairwise share U, so they take all k+1 colors, each exactly once. Every color class is therefore a Steiner system S(k−1, k, 2k). Taking derived designs k−5 times leaves an S(4, 5, k+5). No S(4, 5, 15) exists (Mendelsohn and Hung, 1972), and no S(4, 5, 17) either (Östergård and Pottonen, 2008). That rules out k = 10 and k = 12. [paper.tex](paper.tex) has the details.

The method stops there: k = 16 would need to rule out an S(4, 5, 21), and k = 18 an S(6, 7, 25). Nobody knows whether those exist. For any k ≥ 7 the same chain would also give an S(6, 7, k+7), and no Steiner system with t ≥ 6 has ever been constructed explicitly.

The same two cases were found independently, a day earlier, in [formal-conjectures pull request #8338](https://github.com/google-deepmind/formal-conjectures/pull/8338) (26 November 2026).

## Lean

`Erdos835.steiner_of_property` turns a coloring into a Steiner system S(t, t+1, k+1+t) for every t < k. `not_property_10` and `not_property_12` take the nonexistence of S(4, 5, 15) and S(4, 5, 17) as explicit hypotheses, because those facts come from exhaustive computer searches. `Property` is copied verbatim from formal-conjectures.

| File | Contents |
|---|---|
| `steiner.lean` | Steiner systems and derived designs |
| `coloring.lean` | the property, and why each color class is a Steiner system |
| `main.lean` | the main theorem and the cases k = 10 and k = 12 |

## Structural research (work in progress)

[Research notes](research_notes.md) give written proofs of an odd-graph cover formulation, a restriction on color-preserving point permutations (in particular, a hypothetical coloring for k = 16 has trivial color-fixing group), and a lower bound of $2^k$ on the size of each two-color component. These are not Lean-verified and do not rule out a new value of k. Novelty has not been established.

## Scripts

| Script | Checks | Result |
|---|---|---|
| [`check_structural.py`](scripts/check_structural.py) | Balanced identities, negative controls and prime-order cycle types for $2\le k\le100$ | Passed (17,635 cycle types) |

## Prior and independent work

See the [problem page](https://www.erdosproblems.com/835), [forum](https://www.erdosproblems.com/forum/thread/835) and [literature summary](https://erdosproblems.ai/wiki/problems/set_systems/E0835). The latter records earlier exclusions of k = 10,12 in December 2025 and the derived-design argument in May 2026, as well as earlier complement-symmetry arguments. Direct verification of these forum dates remains pending; see the audit in the research notes. The original paper is unchanged.
