# Erdős #195

What is the largest k such that every permutation of ℤ contains a monotone k-term arithmetic progression? It is known that 3 ≤ k ≤ 4. To show k = 3 it would be enough to build a permutation of ℤ with no monotone 4-term progression.

**Status: explored.** No such permutation was found: every naive construction breaks on a chain of forced placements.

## What was tried

Key observation: if a, b, x appear in that order in the permutation, with x = 2b − a, then e = 2x − b must be placed before x. Otherwise a, b, x, e would be monotone. So placing one value requires another to be placed first, and the requirement chains.

- Dyadic blocks ±[2^k, 2^(k+1)), each block ordered by recursive parity (four variants): all four have a monotone 4-term progression within the first 4 to 8 positions.
- Greedy, placing the smallest |x| that respects the rule above: it never places −5, 6, 7, …, because the chains of requirements are infinite.
- Greedy that resolves the requirements first (depth 5 to 40): it fails at x = 5, and the requirements grow exponentially (up to about 10⁴).

A real construction would need a global structure that never leaves a monotone 3-term progression whose continuation is still pending. None was found.

## Scripts

`scripts/blocks.py` prints the length and the elements of one dyadic-block candidate. Its arguments are the variant (`NP`, `PN`, `full` or `alt`) and the number of blocks K.

```bash
python3 scripts/blocks.py NP 4
```

`scripts/count_ap4.c` reads n and then n integers from standard input. It counts the monotone 4-term progressions and reports the earliest position at which one is completed.

```bash
cc -O2 -o count_ap4 scripts/count_ap4.c
python3 scripts/blocks.py NP 4 | ./count_ap4
```

`scripts/greedy.c` runs the greedy construction for N steps and writes the sequence to `greedy_seq.txt` in the current directory.

```bash
cc -O2 -o greedy scripts/greedy.c && ./greedy 1000
```

`scripts/greedy_deps.py` is the greedy that resolves requirements first. N is the range [−N, N] to cover and DEPTH is the maximum recursion depth.

```bash
python3 scripts/greedy_deps.py 10 20
```
