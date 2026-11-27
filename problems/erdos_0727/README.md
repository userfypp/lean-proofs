# Erdős #727

Let k ≥ 2. Are there infinitely many n with ((n+k)!)² ∣ (2n)!? The question is open for every k.

**Status: partial.** The case k = 2 is proved in Lean, with no `sorry` and only the standard axioms. Nobody independent has reviewed it yet.

## Result

`Erdos727.statement` says that infinitely many n satisfy ((n+2)!)² ∣ (2n)!. `Erdos727.erdos_727_k_2` is the formal-conjectures statement, copied verbatim and derived from it. These two statements, in `lean/statement.lean` and `lean/formal_conjectures.lean`, are all you have to trust.

The proof formalizes the candidate argument of [Rexyysilent/erdos-727-k2-candidate](https://github.com/Rexyysilent/erdos-727-k2-candidate) (September 2026). That note claims that n = 6t² + 11t + 3 works for at least 25.9% of t. [paper.pdf](paper.pdf) gives the full proof.

## Idea

Since ((n+2)!)² = ((n+1)(n+2))²·(n!)², the condition is ((n+1)(n+2))² ∣ C(2n, n). By Kummer's theorem, v_p(C(2n, n)) is the number of carries when n + n is added in base p. A prime p dividing n+1, or n+2 with p ≥ 5, gives one carry for free and needs a second one.

For n = 6t² + 11t + 3 we have n+1 = (2t+1)(3t+4) and n+2 = (t+1)(6t+5). Four kinds of primes need different arguments:

1. Fixed primes: almost every t gives enough carries (Lemma 1, by Hensel lifting and counting digits).
2. Small primes that grow with t contribute almost nothing (Lemma 2).
3. Medium primes: the digits of n in base p are equidistributed (Lemma 3, via Weyl sums and van der Corput's second-derivative test).
4. Large primes dividing 6t+5: counted with prime sums; they cost ½·log 3.

A union bound shows that at most ½·log 3 + 4·Σ_{J≥4} 2^(1−J)·log((J+1)/J) ≈ 0.741 of the t fail.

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
| `analytic/` | prime sums from θ(x) ~ x, Weyl differencing, van der Corput, counting in boxes |

## Numbers

`scripts/search.c` counts good n ≤ x and matches OEIS A389396:

| x | 10³ | 10⁴ | 10⁵ | 10⁶ | 10⁷ | 10⁸ |
|---|---:|---:|---:|---:|---:|---:|
| good n ≤ x | 3 | 55 | 913 | 11 205 | 126 468 | 1 364 676 |

`scripts/family.c` gives the share of good t in the family. It climbs slowly toward 0.259, as you would expect from an asymptotic bound with logarithmic error terms:

| t in | share |
|---|---:|
| [0, 10³) | 0.120 |
| [10³, 2·10³) | 0.159 |
| [10⁴, 2·10⁴) | 0.188 |
| [10⁵, 2·10⁵) | 0.217 |
| [10⁶, 10⁶ + 10⁵) | 0.231 |
| [10⁷, 10⁷ + 10⁵) | 0.247 |
| [10⁸, 10⁸ + 2·10⁴) | 0.254 |

```bash
cc -O2 -o search scripts/search.c && ./search 1000000
```

```bash
cc -O2 -o family scripts/family.c && ./family 100000 200000
```
