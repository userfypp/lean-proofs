# Rivera's conjecture on kth roots of permutations

L. M. Rivera, *On the parity of kth roots of permutations*, [arXiv:2611.38356](https://arxiv.org/abs/2611.38356) (27 November 2026), Conjecture 1.4.

For $k \ge 1$ and $c \ge 0$ let

$$T_k(c) = \sum_{\pi \in S_c,\ \pi^k = 1} \operatorname{sgn}(\pi)$$

be the signed number of solutions of $x^k = 1$ in $S_c$. Rivera shows that, for even $k$, a permutation that has $k$th roots and $c_1$ fixed points has as many even as odd $k$th roots exactly when $T_k(c_1) = 0$. Using congruences modulo the primes not dividing $k$ and Størmer's theorem, he shows that $T_k$ has finitely many zeros, and that every prime factor of $c(c-1)$ divides $k$ at a zero. He conjectures more, and checks it for $c \le 40$:

> **Conjecture 1.4.** If $k$ is even, $c \ge 2$ and $T_k(c) = 0$, then $c(c-1) \mid k$.

**Status: proved, by a written proof (not formalized in Lean).** It follows from the exact $p$-adic valuation below.

## Result

**Theorem.** Let $k$ be even, $p$ a prime, $a = v_p(k)$ and $q = p^{a+1}$. If $c \equiv 0$ or $1 \pmod q$, write $N = \lfloor c/q \rfloor$. Then

$$v_p\bigl(T_k(c)\bigr) = v_p(c!) - N(a+1) - v_p(N!).$$

In particular $T_k(c) \ne 0$.

**Corollary (Conjecture 1.4).** Let $k$ be even, $c \ge 2$ and $T_k(c) = 0$. If some prime $p$ had $p^{v_p(k)+1} \mid c(c-1)$, then, since $c$ and $c-1$ are coprime, $c \equiv 0$ or $1 \pmod{p^{v_p(k)+1}}$, and the Theorem gives $T_k(c) \ne 0$. Hence $v_p(c(c-1)) \le v_p(k)$ for every $p$, that is, $c(c-1) \mid k$. $\square$

For $a = 0$ the Theorem says $p \nmid T_k(c)$ when $p \nmid k$ and $c \equiv 0, 1 \pmod p$. That is the case of Rivera's Theorem 1.2 used in his Corollary 1.3.

## Proof of the Theorem

Throughout, $v = v_p$ on $\mathbb{Q}$, and $\mathbb{Z}_{(p)}$ is the ring of rationals with denominator prime to $p$.

**1. Generating function.** An $\ell$-cycle has sign $(-1)^{\ell-1}$, and $\pi^k = 1$ exactly when every cycle length divides $k$. By the exponential formula,

$$F(x) := \sum_{c \ge 0} T_k(c) \frac{x^c}{c!} = \exp\Bigl(\sum_{\ell \mid k} (-1)^{\ell-1}\frac{x^\ell}{\ell}\Bigr) = \exp\Bigl(-\sum_{\ell \mid k} \frac{(-x)^\ell}{\ell}\Bigr).$$

**2. Splitting off a $p$-integral factor.** Write $k = p^a k'$ with $p \nmid k'$. The divisors of $k$ are the numbers $d p^i$ with $d \mid k'$ and $0 \le i \le a$. Let $\Lambda_\infty = \{d p^i : d \mid k',\ i \ge 0\}$ and

$$E(y) = \exp\Bigl(\sum_{\ell \in \Lambda_\infty} \frac{y^\ell}{\ell}\Bigr) = \prod_{d \mid k'} \exp\Bigl(\frac1d \sum_{i \ge 0} \frac{(y^d)^{p^i}}{p^i}\Bigr) = \prod_{d \mid k'} \mathrm{AH}(y^d)^{1/d},$$

where $\mathrm{AH}(z) = \exp(\sum_{i \ge 0} z^{p^i}/p^i)$ is the Artin–Hasse exponential. By Dwork's lemma, $\mathrm{AH}(z) \in 1 + z\mathbb{Z}_{(p)}[[z]]$. Since $1/d \in \mathbb{Z}_{(p)}$, the binomial series gives $\mathrm{AH}(y^d)^{1/d} \in 1 + y\mathbb{Z}_{(p)}[[y]]$. Hence $E(y) \in 1 + y\mathbb{Z}_{(p)}[[y]]$. The coefficient of $y$ in $E$ is $1$, which comes from $\ell = 1$. Therefore

$$F(x) = V(x)\,\exp R(x), \qquad V(x) = E(-x)^{-1} \in 1 + x + x^2\mathbb{Z}_{(p)}[[x]],$$

$$R(x) = \sum_{d \mid k'} \sum_{i \ge a+1} \rho_{d p^i}\, x^{d p^i}, \qquad \rho_{d p^i} = \frac{(-1)^{d p^i}}{d p^i},\quad v(\rho_{d p^i}) = -i.$$

Every exponent in $R$ is divisible by $q = p^{a+1}$.

**3. The coefficients of $\exp R$.** Put $g(N) = N(a+1) + v(N!)$ and $e_n = [x^n]\exp R$. Then $e_n = 0$ unless $q \mid n$. Also $v(e_{qN}) = -g(N)$, and every monomial of $e_{qN}$ has valuation at least $-g(N)$.

Expand $\exp R = \prod_t \sum_{m \ge 0} \rho_t^m x^{tm}/m!$ over the exponents $t = d p^{a+1+s}$ ($d \mid k'$, $s \ge 0$). A monomial of degree $qN$ is given by multiplicities $m_t$ with $\sum_t m_t t = qN$. Its valuation is $-\sum_t m_t(a+1+s_t) - \sum_t v(m_t!)$. Put $N_t = m_t t/q = m_t d_t p^{s_t}$, so that $\sum_t N_t = N$ and $N_t \ge m_t$. Then

$$(a+1)N_t - m_t(a+1+s_t) = m_t\bigl[(a+1)(d_t p^{s_t} - 1) - s_t\bigr] \ge 0.$$

This is at least $m_t$ unless $(d_t, s_t) = (1, 0)$:

- if $s_t = 0$ and $d_t \ge 2$, the bracket is $(a+1)(d_t-1) \ge 1$;
- if $s_t \ge 1$ and $p$ is odd, it is at least $p^{s_t} - 1 - s_t \ge 1$;
- if $s_t \ge 1$ and $p = 2$, then $a \ge 1$ because $k$ is even, and it is at least $2(2^{s_t}-1) - s_t \ge 1$.

Moreover $\sum_t v(m_t!) \le v((\sum_t m_t)!) \le v(N!)$, because multinomial coefficients are integers and $\sum_t m_t \le N$. So every monomial has valuation at least $-g(N)$, with equality only for the single monomial $\rho_q^N x^{qN}/N!$, whose valuation is exactly $-N(a+1) - v(N!) = -g(N)$. By the ultrametric inequality, $v(e_{qN}) = -g(N)$.

**4. Conclusion.** Let $c = qN + \varepsilon$ with $\varepsilon \in \{0, 1\}$. Since $e_n = 0$ for $q \nmid n$,

$$[x^c]F = \sum_{N'=0}^{N} [x^{c - qN'}]V \cdot e_{qN'}.$$

- The term $N' = N$ is $e_{qN}$ times $[x^\varepsilon]V = 1$, so it has valuation $-g(N)$.
- Every other term has valuation at least $-g(N') \ge -g(N) + (a+1) > -g(N)$, because $V$ has $p$-integral coefficients.

Hence $v([x^c]F) = -g(N)$, and $v(T_k(c)) = v(c!) - g(N)$. $\blacksquare$

## Checks

The checks were written to find errors, not to confirm the proof. Each check was also run on a deliberately wrong variant to make sure it can fail.

| Script | What it checks | Result |
|---|---|---|
| `scripts/brute_force.py` | $T_k(c)$ by enumerating all of $S_c$, against the recurrence used elsewhere ($c \le 9$, $k \le 60$) | 600 cases, no mismatch |
| `scripts/exhaustive.c` | every even $D \mid \operatorname{lcm}(1,\dots,40)$ and $c \le 40$. Since $T_k(c)$ depends on $k$ only through $\gcd(k, \operatorname{lcm}(1,\dots,c))$, this covers every $k$ for $c \le 40$ | 224,849 zeros, all with $c(c-1) \mid k$; valuation formula correct in 1,243,136 cases |
| `scripts/check.py` | the valuation formula for every even $k \le 720$ ($c \le 80$) and 60 random even $k = 2^j \prod p^{e_p}$ with $j \le 7$, odd primes $p \le 37$, $e_p \le 3$ ($c \le 300$); Conjecture 1.4 for $k \le 720$, $c \le 80$ | 103,463 cases, no failure |
| `scripts/proof_steps.py` | each intermediate claim of the proof in exact rational arithmetic, up to degree 48, for 64 pairs $(k, p)$: the generating function, $p$-integrality of $E$ and $V$, $V = 1 + x + \cdots$, the factorization $F = V \exp R$, the degrees and exact valuations of $e_n$, and the strict dominance of the pure monomial (309 monomials enumerated) | no failure |

Mutation tests. Requiring $2c(c-1) \mid k$ instead of $c(c-1) \mid k$ gives 47,450 reported violations in `exhaustive.c`. Dropping $v_p(N!)$ from the formula gives 431,104 mismatches. Using $+x^\ell/\ell$ instead of $(-x)^\ell/\ell$ in $R$ breaks the factorization check, and replacing $a+1$ by $a$ in $g(N)$ breaks the valuation check. The formula is not sensitive to the sign convention: the unsigned count satisfies the same valuation, by the same proof. The sign is checked by the brute-force enumeration.

```bash
python3 scripts/check.py
python3 scripts/brute_force.py
python3 scripts/proof_steps.py
cc -O2 -o exhaustive scripts/exhaustive.c -lgmp && ./exhaustive
```

The computations support the proof but are not part of it.

## Prior work

Rivera proves the radical version, $\operatorname{rad}(c(c-1)) \mid k$, and verifies the conjecture for $c \le 40$. On 1 December 2026 I found no later proof in the following places:

- arXiv;
- the `main` and `research` branches of [1337isnot1337/solved-conjectures](https://github.com/1337isnot1337/solved-conjectures);
- a web search.

I could not search DataCite or Zenodo, because the session's network blocks them.

The argument uses one standard external fact, Dwork's lemma for the Artin–Hasse exponential; see, e.g., N. Koblitz, *p-adic Numbers, p-adic Analysis, and Zeta-Functions*, Chapter IV. It has no Lean formalization here.
