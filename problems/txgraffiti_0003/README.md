# TxGraffiti Conjecture 3

TxGraffiti conjectured that every r-regular graph G with r ≥ 1 satisfies i(G) ≤ μ*(G). Here i is the independent domination number and μ* is the size of a smallest maximal matching, which equals the edge domination number γₑ ([Davila, Brimkov and Pepper, arXiv:2507.17780](https://arxiv.org/abs/2507.17780), Conjecture 3). [formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Arxiv/2507.17780/3.lean) lists it as open.

**Status: proved (false).** For every t ≥ 1 there is a 3t-regular graph on 50t vertices with

μ*(G) ≤ 15t < 16t ≤ i(G),

and in fact i(G) = 16t.

So the inequality fails in **every degree divisible by 3**. The Lean proof covers all t at once.

## What was known

- The weaker inequality γ(G) ≤ γₑ(G) was conjectured by Baste, Fürst, Henning, Mohr and Rautenbach (Discrete Appl. Math. 2020). Gupta proved it for every Δ ≥ 7 ([arXiv:2608.22498](https://arxiv.org/abs/2608.22498)). That paper also notes that the TxGraffiti inequality is open for every Δ ≥ 3.
- A 50-vertex cubic graph with i = γ = 16 > 15 = γₑ was released in 2026 (Zenodo 10.5281/zenodo.21852504). [Afrasyab, arXiv:2609.10783](https://arxiv.org/abs/2609.10783) showed that γ = 16 for it too, so both conjectures fail for Δ = 3.
- A research log of 24 November 2026 ([mateososa48/regular-graph-domination](https://github.com/mateososa48/regular-graph-domination)) lists Δ = 4, 5, 6 as open, and the TxGraffiti inequality as unsettled for Δ ≥ 7.

## New here

1. **Every degree divisible by 3.** Let G be a cubic graph with i(G) > μ*(G). Replace each vertex by t pairwise non-adjacent twins, joining two copies whenever the original vertices are adjacent. The result is 3t-regular. A maximal independent set of the blow-up is a union of whole twin classes, so i multiplies by t. A matching of size μ*(G) lifts to a maximal matching of size t·μ*(G). Hence i − μ* ≥ t.

   For t ≥ 3 this gives Δ-regular graphs with Δ ≥ 9 where i > γₑ, although γ ≤ γₑ holds there by Gupta's theorem. The two conjectures therefore separate in every degree 9, 12, 15, …

2. **A different cubic counterexample, with a short proof.** The base graph is the incidence graph of a 3-CNF built from a 7-variable gadget U(a), found by computer search. U(a) has ten clauses, every literal occurs exactly twice, and a occurs twice. The formula is U(x) ∧ U(¬x), with 15 variables and 20 clauses. For partial assignments in which every unassigned variable has both literals in clauses with no true literal, count the assigned variables plus the clauses with no true literal. The gadget satisfies:
   - this count is ≥ 7 when a is true;
   - it is ≥ 8 otherwise.

   Each bound is checked over the 3⁷ partial assignments of the gadget. Independent dominating sets of the graph correspond exactly to such partial assignments, and their size is this count. So i ≥ 7 + 8 + 1 = 16 in every case. The perfect matching on the variable pairs is maximal and has 15 edges.

   The graph is not claimed to be non-isomorphic to the earlier one. Its proof never enumerates the 3¹⁵ assignments of the whole formula.

## Still open

- Δ = 4, 5, 7, 8, 10, … for the TxGraffiti inequality.
- Δ = 4, 5, 6 for γ ≤ γₑ. The blow-ups say nothing about γ. For Δ = 6 the 100-vertex blow-up is within Gupta's verified range (γ ≤ γₑ up to 140 vertices).

The blow-up argument does not reach Δ = 4 from these cubic formula graphs: a twin blow-up needs equal class sizes on the two literals of a variable, and then the degree equations have no positive solution for Δ = 4.

## Lean

`Txgraffiti3.main` proves, for every t ≥ 1, that `G t` is `3t`-regular, `saturationNumber (G t) ≤ 15t` and `16t ≤ indepDominationNumber (G t)`. `exists_regular_counterexample` restates this for every degree Δ with 3 ∣ Δ and Δ > 0. `not_statement` refutes the formal-conjectures statement. The definitions are copied verbatim from formal-conjectures. All three theorems use only the standard axioms.

| File | Contents |
|---|---|
| `defs.lean` | the formal-conjectures definitions and statement |
| `gadget.lean` | the gadget and its finite check (`decide +kernel`, about a minute) |
| `formula.lean` | the formula U(x) ∧ U(¬x) and the bound 16 for every valid partial assignment |
| `graph.lean` | the graphs `G t`: regularity, the maximal matching, independent dominating sets |
| `main.lean` | the main theorems |

## Scripts

```bash
cc -O2 -o check scripts/check.c && ./check
```

`check.c` builds the 50-vertex graph and computes μ* = 15, i = 16 and γ = 16 by exact branch and bound, in about two seconds. So this graph also refutes γ ≤ γₑ for Δ = 3, like the earlier one.

```bash
cc -O2 -o search_gadget scripts/search_gadget.c -lm && ./search_gadget 7 200000 1
```

`search_gadget.c` finds gadgets of this kind in seconds.

```bash
cc -O2 -o regular_check scripts/regular_check.c
nauty-geng -cq -d4 -D4 14 | ./regular_check
```

`regular_check.c` reads graph6 lines and reports graphs with i > μ*. Run on all connected regular graphs, it found no counterexample for:

| Degree | Orders |
|---|---|
| 3 | n ≤ 20 |
| 4 | n ≤ 14 |
| 5 | n ≤ 14 |
| 6 | n ≤ 13 |

These ranges are smaller than those in the research log above.

OR-Tools CP-SAT independently gives i = 32 for the 6-regular blow-up (100 vertices) and i = 48 for the 9-regular one (150 vertices).
