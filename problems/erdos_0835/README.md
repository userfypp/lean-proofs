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

## Search

`scripts/search.c` looks for an S(t, t+1, v) as an exact cover with dancing links. For S(4, 5, 15) it fixes seven blocks, which loses no generality:

```bash
cc -O2 -o search scripts/search.c
./search 15 4 0,1,2,3,4 0,1,2,5,6 0,1,2,7,8 0,1,2,9,10 0,1,2,11,12 0,1,2,13,14 0,1,3,5,7
```

With the same normalization it finds S(2, 3, 7), S(3, 4, 8) and S(4, 5, 11) at once. Setting `NP`, `ID` and `SPLIT` splits the search over processes. On S(4, 5, 15) it did not finish: nine processes explored 2.4·10¹⁰ nodes in about 20 CPU hours without finding one.
