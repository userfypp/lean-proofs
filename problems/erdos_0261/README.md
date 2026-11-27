# Erdős #261

Part (iii), open: is there a rational x with at least 2^ℵ₀ representations x = Σ a_k / 2^(a_k), with the a_k distinct positive integers (an infinite sequence)?

**Status: explored.** Part (iii) for x = 1 reduces to one integer orbit returning to 0 infinitely often; no proof of that is known.

## What was tried

The family n_m = 2^(m+1) − m − 2, with f(n_m) = Σ_{n_m<k≤n_m+m} f(k) and f(k) = k·2^(−k), was found independently. It turned out to be the Borwein–Loring family (1990), cited in formal-conjectures.

### Reduction to integer dynamics

Let A be a representation of y, and let r_k = y − Σ_{a∈A, a<k} f(a). Define z_k = 2^k·r_k − (k+1), the deviation from "half of the tail". Then:

- z_(k+1) = 2z_k − k·s_k, with s_k = +1 if k ∈ A and s_k = −1 otherwise.
- Every representation satisfies |z_k| ≤ k+1 for all k. Conversely, every sequence with that bound defines a representation.
- If |z_k| ≥ 2, the choice is forced: s_k = sign z_k. There is a branching only when |z_k| ≤ 1.
- z = ±(k+1) are absorbing states (full tail or finite representation), and they are not entered from outside without choosing to.
- If y is dyadic, the z_k are integers from some point on.

The set of representations is closed in {0,1}^ℕ, so it is countable or has cardinality 2^ℵ₀.

### The case y = 1

For y = 1, z_1 = 0 (the "center"). From a center, the two choices give symmetric orbits (z ↔ −z). These two orbits do not separate again until they return together to the center, because the branchings at |z| = 1 give only one nontrivial branch. Hence the nontrivial infinite representations of 1 are exactly 2^Z, where Z is the number of zeros of the canonical orbit Ω:

z_1 = 0, and z_(k+1) = −k if z_k = 0; 2z_k − k if z_k > 0; 2z_k + k if z_k < 0.

Equivalence (provable): 1 has 2^ℵ₀ representations if and only if Ω has infinitely many zeros. Also, each zero at time v gives a balanced window [u, v): Σ_{k∈[u,v)} ±f(k) = 0.

Zeros of Ω computed up to k = 8·10⁹: 1, 3, 79, 235, 431, 1503, 2943, 6059, 6619, 18911, 54223, 302467995, 1772665631, 2148845167, 5145362667. So 1 has at least 2^15 distinct infinite representations.

Observations:

- Orbits leaving the center at any u ≤ 300 merge into Ω before its next zero.
- Return times have a heavy tail, consistent with a return probability of about 1/(2k) per step. That heuristic predicts infinitely many zeros.
- What is missing is a proof. It is a "shrinking target" problem for one specific deterministic orbit, and there is currently no route to a proof.

### Dead ends

- **Borwein–Loring gadgets alone.** They require z_(n_m) = 0 exactly, which is equivalent to balanced windows. For a fixed rational, the heuristic gives only finitely many hits.
- **Periodic sets.** Every pair (B, C) with equal sums needs a run of about log₂ n consecutive integers near its minimum. So it cannot fit in a periodic set.

## Scripts

`scripts/orbit_zeros.c` prints the zeros of Ω below N, one per line.

```bash
cc -O2 -o orbit_zeros scripts/orbit_zeros.c && ./orbit_zeros 8000000000
```

`scripts/orbit_returns.c` follows the canonical orbit from the center at each u = 1, …, U (starting with z_(u+1) = −u) and prints the first six return times below N for each u.

```bash
cc -O2 -o orbit_returns scripts/orbit_returns.c && ./orbit_returns 300 1000000
```

`scripts/z_dynamics.py` runs the dynamics for a dyadic y, keeping every branch. From the starting step K0 and the integer z0, it goes up to N and prints the branching events (step, number of live states, the states with |z| ≤ 1, total multiplicity), then the number of live states at the end.

```bash
python3 scripts/z_dynamics.py 1 0 60
```
