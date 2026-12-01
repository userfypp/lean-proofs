# Rivera's conjecture on kth roots of permutations

L. M. Rivera, *On the parity of kth roots of permutations*, [arXiv:2611.38356](https://arxiv.org/abs/2611.38356) (27 November 2026), Conjecture 1.4.

For $k \ge 1$ and $c \ge 0$ let

$$T_k(c) = \sum_{\pi \in S_c,\ \pi^k = 1} \operatorname{sgn}(\pi)$$

be the signed number of solutions of $x^k = 1$ in $S_c$. Rivera shows that, for even $k$, a permutation that has $k$th roots and $c_1$ fixed points has as many even as odd $k$th roots exactly when $T_k(c_1) = 0$. Using congruences modulo the primes not dividing $k$ and Størmer's theorem, he shows that $T_k$ has finitely many zeros, and that every prime factor of $c(c-1)$ divides $k$ at a zero. He conjectures more, and checks it for $c \le 40$:

> **Conjecture 1.4.** If $k$ is even, $c \ge 2$ and $T_k(c) = 0$, then $c(c-1) \mid k$.

**Status: proved and formalized in Lean** (`lean/main.lean`, theorem `RiveraKthRoots.rivera_conjecture`), for every $k$, with no parity assumption. It follows from the exact $p$-adic valuation below (`RiveraKthRoots.valuation`). Both theorems use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Result

**Theorem.** Let $k \ge 1$, $p$ a prime, $a = v_p(k)$ and $q = p^{a+1}$. If $c \equiv 0$ or $1 \pmod q$, write $N = \lfloor c/q \rfloor$. Then

$$v_p\bigl(T_k(c)\bigr) = v_p(c!) - N(a+1) - v_p(N!).$$

In particular $T_k(c) \ne 0$.

**Corollary (Conjecture 1.4).** Let $T_k(c) = 0$. If $k = 0$ there is nothing to prove. Otherwise $c \ge 2$, since $T_k(0) = T_k(1) = 1$. If some prime $p$ had $p^{v_p(k)+1} \mid c(c-1)$, then, since $c$ and $c-1$ are coprime, $c \equiv 0$ or $1 \pmod{p^{v_p(k)+1}}$, and the Theorem gives $T_k(c) \ne 0$. Hence $v_p(c(c-1)) \le v_p(k)$ for every $p$, that is, $c(c-1) \mid k$. $\square$

For $a = 0$ the Theorem says $p \nmid T_k(c)$ when $p \nmid k$ and $c \equiv 0, 1 \pmod p$. That is the case of Rivera's Theorem 1.2 used in his Corollary 1.3.

## Proof of the Theorem

Throughout, $v = v_p$ on $\mathbb{Q}$, a rational is *$p$-integral* if it is $0$ or has $v \ge 0$, and $\theta = x\,\frac{d}{dx}$, which multiplies the coefficient of $x^n$ by $n$. Write $k = p^a k'$ with $p \nmid k'$, and $g(N) = N(a+1) + v(N!)$. Then $g(N) - g(N-1) = (a+1) + v(N) \ge 1$.

**1. Recurrence** (`lean/perm.lean`). Let $F = \sum_c T_k(c)\,x^c/c!$. Group the permutations by cycle type. Then $T_k(c)/c! = \sum_m \operatorname{sgn}(m)/z_c(m)$, where $m$ runs over the cycle types whose parts all divide $k$ and $z_c(m)$ is the order of the centralizer. Removing one part of $m$ gives

$$\theta F = G_k F, \qquad G_k = \sum_{\ell \mid k} (-1)^{\ell-1} x^\ell, \qquad F(0) = 1.$$

**2. A $p$-integral factor** (`lean/integrality.lean`). Let $\Lambda_\infty = \{\ell \ge 1 : \ell \mid k\,p^\ell\}$. These are the $\ell$ whose prime-to-$p$ part divides $k'$. Let $G_\infty = \sum_{\ell \in \Lambda_\infty} (-1)^\ell x^\ell$. For every $D$, consider the finite product

$$A = \prod_{d \mid k'} \prod_{\substack{1 \le n \le D \\ p \nmid n}} \bigl(1 - (-x)^{dn}\bigr)^{-\mu(n)/(dn)}.$$

- $A(0) = 1$.
- $A$ has $p$-integral coefficients. Each exponent $\mu(n)/(dn)$ is $p$-integral, and $\binom{-\alpha}{j}$ is $p$-integral when $\alpha$ is, because $\mathbb{Z}_p$ is a binomial ring.
- $\theta A = G_\infty A$ up to degree $D$. The logarithmic derivative is
  $$\frac{\theta A}{A} = \sum_N (-1)^N x^N \sum_{d \mid k'} \sum_{p \nmid n,\ dn \mid N} \mu(n),$$
  and by Möbius inversion the inner sum is $[N \in \Lambda_\infty]$ for $N \le D$.

$A$ is the truncation of $E(-x)$, where $E(y) = \exp \sum_{\ell \in \Lambda_\infty} y^\ell/\ell = \prod_{d \mid k'} \mathrm{AH}(y^d)^{1/d}$ and $\mathrm{AH}$ is the Artin–Hasse exponential. The product formula proves the $p$-integrality directly, without Dwork's lemma.

**3. The coefficients of $e = AF$** (`lean/core.lean`). By steps 1 and 2, $\theta e = (G_\infty + G_k)\,e$ up to degree $D$. Look at the coefficient of $x^\ell$ in $G_\infty + G_k$:

- If $\ell \mid k$, then $\ell \in \Lambda_\infty$ and the two coefficients cancel.
- Every other $\ell \in \Lambda_\infty$ is a multiple of $q$: its prime-to-$p$ part divides $k$, so its $p$-part does not.

Hence $G_\infty + G_k = \sum_{t \ge 1} \gamma_t x^{qt}$ with $\gamma_t \in \{0, \pm 1\}$. Moreover $\gamma_1 = \pm 1$, because $q \in \Lambda_\infty$ and $q \nmid k$. From $n e_n = \sum_{t \ge 1} \gamma_t e_{n-qt}$ and $e_0 = 1$, induction on $n$ gives:

- $e_n = 0$ unless $q \mid n$.
- $v(e_{qN}) = -g(N)$. In $qN\,e_{qN} = \sum_t \gamma_t e_{q(N-t)}$, the term $t = 1$ has valuation $-g(N-1)$, and the terms $t \ge 2$ have valuation at least $-g(N-2) > -g(N-1)$. Dividing by $qN$ subtracts $(a+1) + v(N)$.

**4. Conclusion** (`lean/core.lean`). $A_1 = -1$ because $1 \in \Lambda_\infty$. So $V = A^{-1} = 1 + x + \cdots$ has $p$-integral coefficients, and $F = V e$. Let $c = qN + \varepsilon$ with $\varepsilon \in \{0, 1\}$. In

$$[x^c]F = \sum_{N'=0}^{N} [x^{c - qN'}]V \cdot e_{qN'}$$

the term $N' = N$ is $e_{qN}$, of valuation $-g(N)$. Every other term has valuation at least $-g(N') > -g(N)$. Hence $v(T_k(c)/c!) = -g(N)$. $\blacksquare$

The first version of this proof expanded the exponential of the tail of $\log F$ into monomials, and needed $k$ even when $p = 2$. The recurrence in step 3 removes that restriction.

## Lean

| File | Content |
|---|---|
| `lean/valuation.lean` | ultrametric bookkeeping for `padicValRat`; the operator $\theta$ |
| `lean/core.lean` | steps 3 and 4, for any sequence with $\theta F = G_k F$ and $F(0) = 1$, and any $A$ as in step 2 |
| `lean/perm.lean` | $T_k(c)$ as a sum over `Equiv.Perm (Fin c)`; step 1 |
| `lean/integrality.lean` | step 2 |
| `lean/main.lean` | the Theorem (`valuation`) and the Conjecture (`rivera_conjecture`) |

```lean
def T (k c : ℕ) : ℤ := ∑ σ : Perm (Fin c) with σ ^ k = 1, (Perm.sign σ : ℤ)

theorem rivera_conjecture (k c : ℕ) (h : T k c = 0) : c * (c - 1) ∣ k
```

## Checks

The proof is checked in Lean. These computations predate the formalization. They were written to find errors, not to confirm the proof, and each was also run on a deliberately wrong variant to make sure it can fail.

| Script | What it checks | Result |
|---|---|---|
| `scripts/brute_force.py` | $T_k(c)$ by enumerating all of $S_c$, against the recurrence used elsewhere ($c \le 9$, $k \le 60$) | 600 cases, no mismatch |
| `scripts/exhaustive.c` | every even $D \mid \operatorname{lcm}(1,\dots,40)$ and $c \le 40$. Since $T_k(c)$ depends on $k$ only through $\gcd(k, \operatorname{lcm}(1,\dots,c))$, this covers every even $k$ for $c \le 40$ | 224,849 zeros, all with $c(c-1) \mid k$; valuation formula correct in 1,243,136 cases |
| `scripts/check.py` | the valuation formula for every even $k \le 720$ ($c \le 80$) and 60 random even $k = 2^j \prod p^{e_p}$ with $j \le 7$, odd primes $p \le 37$, $e_p \le 3$ ($c \le 300$); Conjecture 1.4 for $k \le 720$, $c \le 80$ | 103,463 cases, no failure |
| `scripts/proof_steps.py` | each intermediate claim of the first version of the proof, in exact rational arithmetic, up to degree 48, for 64 pairs $(k, p)$ | no failure |

Mutation tests:

- Requiring $2c(c-1) \mid k$ instead of $c(c-1) \mid k$ gives 47,450 reported violations in `exhaustive.c`.
- Dropping $v_p(N!)$ from the formula gives 431,104 mismatches.
- Replacing $a+1$ by $a$ in $g(N)$ breaks the valuation check.

The formula is not sensitive to the sign convention: the unsigned count has the same valuation, by the same proof. The brute-force enumeration checks the sign.

```bash
python3 scripts/check.py
python3 scripts/brute_force.py
python3 scripts/proof_steps.py
cc -O2 -o exhaustive scripts/exhaustive.c -lgmp && ./exhaustive
```

## Prior work

Rivera proves the radical version, $\operatorname{rad}(c(c-1)) \mid k$, and verifies the conjecture for $c \le 40$. On 1 December 2026 I found no later proof in the following places:

- arXiv;
- the `main` and `research` branches of [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures);
- a web search.

I could not search DataCite or Zenodo, because the session's network blocks them.
