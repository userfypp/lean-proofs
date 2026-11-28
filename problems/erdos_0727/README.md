# Erdős #727

Let k ≥ 2. Are there infinitely many n with ((n+k)!)² ∣ (2n)!? The problem is listed as open even for k = 2.

**Status: partial.** The cases k = 2 and k = 3 are proved in Lean, with no `sorry` and only the standard axioms. Nobody independent has reviewed them yet. k ≥ 4 is open.

## Result

`Erdos727.K3.erdos_727_k_3` says that infinitely many n satisfy ((n+3)!)² ∣ (2n)!. It is the case k = 3 of `erdos_727` in formal-conjectures, and it implies k = 2. `Erdos727.erdos_727_k_2` is the formal-conjectures k = 2 variant, copied verbatim and proved first. These statements, in the two `statement.lean` and two `formal_conjectures.lean` files under `lean/` and `lean/k3/`, are all you have to trust.

The k = 2 proof formalizes the candidate argument of [Rexyysilent/erdos-727-k2-candidate](https://github.com/Rexyysilent/erdos-727-k2-candidate) (September 2026), which uses n = 6t² + 11t + 3. The k = 3 proof extends that method to n = 210t² + 391t + 179. The family and the treatment of large primes by residue classes are new. [paper.pdf](paper.pdf) gives both proofs.

## Idea

Since ((n+2)!)² = ((n+1)(n+2))²·(n!)², the condition is ((n+1)(n+2))² ∣ C(2n, n). By Kummer's theorem, v_p(C(2n, n)) is the number of carries when n + n is added in base p. A prime p dividing n+1, or n+2 with p ≥ 5, gives one carry for free and needs a second one.

For n = 6t² + 11t + 3 we have n+1 = (2t+1)(3t+4) and n+2 = (t+1)(6t+5). Four kinds of primes need different arguments:

1. Fixed primes: almost every t gives enough carries (Lemma 1, by Hensel lifting and counting digits).
2. Small primes that grow with t contribute almost nothing (Lemma 2).
3. Medium primes: the digits of n in base p are equidistributed (Lemma 3, via Weyl sums and van der Corput's second-derivative test).
4. Large primes dividing 6t+5: counted with prime sums; they cost ½·log 3.

A union bound shows that at most ½·log 3 + 4·Σ_{J≥4} 2^(1−J)·log((J+1)/J) ≈ 0.741 of the t fail.

For k = 3, n+1 = (6t+5)(35t+36), n+2 = (t+1)(210t+181) and n+3 = (14t+13)(15t+14). The argument is the same with six factors, except at primes p > √T. There, whether the second digit of n carries depends only on p modulo the leading coefficient of the factor. It fails for 4/24, 16/48 and 2/6 of the residues of 35t+36, 210t+181 and 14t+13, and never for the other three. Summing over primes in those classes needs the prime number theorem in arithmetic progressions. At most (5/6)·½·log 3 + 6·Σ_{J≥4} 2^(1−J)·log((J+1)/J) ≈ 0.745 of the t fail. Quadratic families stop here: for k = 4 the discriminants of F+1, …, F+4 would be four squares in arithmetic progression, and there are none.

The formal proof differs from the note in three harmless ways. Its van der Corput bound loses a factor √log. Prime ranges are written in T rather than X ≍ 6T. Equation (26) comes from the prime number theorem instead of Mertens.

## Lean files

| File | Contents |
|---|---|
| `statement.lean` | the statement, and its reduction to C(2n, n) |
| `kummer.lean` | carries, p² ≤ 2n, the squarefree criterion |
| `family.lean` | n = F(t) and its four factors |
| `rho.lean` | the constant ρ and ρ > 0 |
| `density.lean` | a density bound implies the statement |
| `digits.lean` | Lemma 3: equidistribution of digits |
| `fixed_primes.lean` | Lemma 1: fixed primes |
| `small_primes.lean` | Lemma 2: small primes that grow with T |
| `large_primes.lean` | primes above √T |
| `bands.lean` | squares and the bands J ≥ 4 |
| `main.lean` | the assembly: the density bound and the statement |
| `formal_conjectures.lean` | the formal-conjectures statement |
| `quadratic/` | Lemmas 1–3 and the third-digit bound for any family n = At² + Bt + C; the k = 2 and k = 3 files instantiate them |
| `k3/` | the k = 3 proof, file by file as above, plus `cofactor.lean` for large primes by residue class |
| `analytic/` | prime sums from θ(x) ~ x and from the prime number theorem in progressions, Weyl differencing, van der Corput, counting in boxes |

## Numbers

`scripts/search.c` counts good n ≤ x for k = 2 and matches OEIS A389396:

| x | 10³ | 10⁴ | 10⁵ | 10⁶ | 10⁷ | 10⁸ |
|---|---:|---:|---:|---:|---:|---:|
| good n ≤ x | 3 | 55 | 913 | 11 205 | 126 468 | 1 364 676 |

`scripts/family.c` gives the share of good t in each family. It keeps rising with t, past the proved constants: ρ ≈ 0.259 and ρ₃ ≈ 0.255 are lower bounds, because the union bound counts overlapping failures more than once.

| t in | k = 2 | k = 3 |
|---|---:|---:|
| [0, 10⁵) | 0.199 | 0.195 |
| [10⁶, 10⁶ + 10⁵) | 0.231 | 0.237 |
| [10⁸, 10⁸ + 10⁵) | 0.255 | 0.271 |
| [10¹⁰, 10¹⁰ + 10⁵) | 0.272 | 0.304 |
| [10¹², 10¹² + 10⁵) | 0.286 | 0.316 |
| [10¹⁴, 10¹⁴ + 10⁵) | 0.297 | 0.333 |

```bash
cc -O2 -o search scripts/search.c && ./search 1000000
```

```bash
cc -O2 -o family scripts/family.c -lm && ./family 3 1000000 100000
```
