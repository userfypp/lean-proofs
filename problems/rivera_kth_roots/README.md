# Rivera's conjecture on kth roots of permutations

L. M. Rivera, *On the parity of kth roots of permutations*, [arXiv:2611.38356](https://arxiv.org/abs/2611.38356) (27 November 2026), Conjecture 1.4.

Let

$$T_k(c) = \sum_{\pi \in S_c,\ \pi^k = 1} \operatorname{sgn}(\pi),$$

the signed number of solutions of $x^k = 1$ in $S_c$. For even $k$, Rivera shows that a permutation with $k$th roots and $c$ fixed points has as many even as odd $k$th roots exactly when $T_k(c) = 0$. He proves that every prime factor of $c(c-1)$ divides $k$ at a zero, and checks the following for $c \le 40$:

> **Conjecture 1.4.** If $k$ is even, $c \ge 2$ and $T_k(c) = 0$, then $c(c-1) \mid k$.

**Status: proved, for every $k$, and checked in Lean.** [paper.pdf](paper.pdf) has the full proof.

## Result

**Theorem.** Let $k \ge 1$, $p$ a prime, $a = v_p(k)$ and $q = p^{a+1}$. If $c \equiv 0$ or $1 \pmod q$ and $N = \lfloor c/q \rfloor$, then

$$v_p\bigl(T_k(c)\bigr) = v_p(c!) - N(a+1) - v_p(N!).$$

In particular $T_k(c) \ne 0$. The conjecture follows: if $p^{v_p(k)+1}$ divided $c(c-1)$, it would divide $c$ or $c-1$, and then $T_k(c) \ne 0$.

## Proof in four steps

1. The exponential generating function $F$ of $T_k$ satisfies $\theta F = G_k F$, where $\theta = x\,\frac{d}{dx}$ and $G_k = \sum_{\ell \mid k} (-1)^{\ell-1} x^\ell$. This follows from counting permutations by cycle type.
2. Let $\Lambda_\infty$ be the set of $\ell \ge 1$ whose prime-to-$p$ part divides $k$, and $G_\infty = \sum_{\ell \in \Lambda_\infty} (-1)^\ell x^\ell$. A finite product of binomial series $(1 - (-x)^{dn})^{-\mu(n)/(dn)}$ gives a series $A \in 1 + x\mathbb{Z}_{(p)}[[x]]$ with $\theta A = G_\infty A$ up to any chosen degree. This is the Artin–Hasse factor, without Dwork's lemma.
3. In $G_\infty + G_k$ the divisors of $k$ cancel and only multiples of $q$ remain, with a unit at $q$. So $e = AF$ is supported on multiples of $q$, and induction gives $v(e_{qN}) = -N(a+1) - v(N!)$.
4. $F = A^{-1} e$, where $A^{-1} = 1 + x + \cdots$ is $p$-integral, and the term $e_{qN}$ dominates the coefficient of $x^c$.

## Lean

```lean
def T (k c : ℕ) : ℤ := ∑ σ : Perm (Fin c) with σ ^ k = 1, (Perm.sign σ : ℤ)

theorem rivera_conjecture (k c : ℕ) (h : T k c = 0) : c * (c - 1) ∣ k
```

`valuation` states the Theorem. Both use only the standard axioms.

| File | Contents |
|---|---|
| `valuation.lean` | valuation bookkeeping and the operator θ |
| `perm.lean` | the definition of T and step 1 |
| `integrality.lean` | step 2 |
| `core.lean` | steps 3 and 4 |
| `main.lean` | the Theorem and the conjecture |

## Scripts

These computations predate the Lean proof. Each one was also run on a deliberately wrong variant, to make sure it can fail. `proof_steps.py` checks an earlier version of the proof, which expanded the exponential into monomials.

| Script | Checks | Result |
|---|---|---|
| `brute_force.py` | $T_k(c)$ by enumerating $S_c$, for $c \le 9$, $k \le 60$ | no mismatch in 600 cases |
| `exhaustive.c` | every even $k$, $c \le 40$ (link with `-lgmp`) | 224,849 zeros, all with $c(c-1) \mid k$; the formula holds in 1,243,136 cases |
| `check.py` | the formula and the conjecture for even $k \le 720$, $c \le 80$, and for random larger $k$ | no failure in 103,463 cases |
| `proof_steps.py` | each claim of the earlier proof, in exact arithmetic up to degree 48 | no failure |

## Prior and independent work

Rivera proves the radical version, $\operatorname{rad}(c(c-1)) \mid k$. Alexander Curtis proved the conjecture for every $k$ independently, on the same day, with the same valuation written as $N\sum_{i=1}^{a}(p^i-1)$: [doi:10.5281/zenodo.24645165](https://doi.org/10.5281/zenodo.24645165), code at [adotlex/rivera-roots](https://github.com/adotlex/rivera-roots). His proof uses Dwork's lemma and is checked numerically. This one avoids Dwork's lemma and is checked in Lean.
