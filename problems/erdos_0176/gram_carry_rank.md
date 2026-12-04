# Erdős #176: a Gram-matrix bound and carry ranks

Source: [erdosproblems.com/176](https://www.erdosproblems.com/176). The results below were obtained by the maintainer with the help of Astra (4 December 2026). They were then checked, corrected and rewritten in this note.

$N(k,\ell)$ is the least $N$ such that every $f\colon[N]\to\{-1,1\}$ has a $k$-term progression $a,a+d,\dots,a+(k-1)d$ in $[N]=\{1,\dots,N\}$, with $a,d\ge1$, whose sum has absolute value at least $\ell$.

## Summary

| Section | Claim | Status |
|---|---|---|
| 1 | $N(k,\ell)\le 4(k-1)+\lceil 2k(k-1)^2/(k-s^2)\rceil$ for $0<\ell\le k$, where $s$ is the largest integer below $\ell$ of the parity of $k$, provided $s$ exists and $s^2<k$. Hence $N(k,c\sqrt k)=O_c(k^2)$ for fixed $c<1$, $N(k,\sqrt k)=O(k^3)$, and $p^2-p+2\le N(p,2)\le 2p^2+2p-4$ for odd primes $p$ | proved here, self-contained |
| 2 | Setting and four facts from the OpenAI preprint on van der Waerden numbers | quoted; see the caveat there |
| 3 | Under random flips with a fixed probability, every progression of low carry rank keeps a fixed fraction of each colour | proved, assuming the facts of Section 2 |
| 4 | Some progressions have carry rank $\Omega(D)$ on every positive fraction of their positions | proved, self-contained |
| 5 | A sufficient condition for a negative answer to "is $N(k,ck)\le C^k$?" | open |

Section 1 is the main result. It is stronger than Theorems 1 and 2 of [paper.pdf](paper.pdf) on their whole range, and its proof is much shorter. Sections 2–5 concern the linear threshold $\ell=ck$ and do not settle it.

## 1. The Gram bound

Fix $N\ge k\ge2$ and put $h=k-1$ and $R=N+1$. A progression of $[N]$ is a pair $(a,d)$ with $a,d\ge1$ and $a+hd\le N$. For $f\colon[N]\to\{-1,1\}$ define
$$S(a,d)=\sum_{u=0}^{h}f(a+ud),\qquad W(a,d)=a\,(R-a-hd),$$
$$T=\sum_{(a,d)}W(a,d),\qquad H=\sum_{x=1}^{N}x(R-x)=\binom{N+2}{3}.$$
Every weight satisfies $W(a,d)\ge1$, and $T>0$ because $(1,1)$ is a progression.

**Proposition 1.** $\sum_{(a,d)}W(a,d)\,S(a,d)^2\ \ge\ kT-\binom k2 H$. Consequently
$$\max_{(a,d)}S(a,d)^2\ \ge\ k-\binom k2\frac HT. \tag{1}$$

*Proof.* Fix $0\le i<j\le h$, and put $r=j-i$, $A=i/r\ge0$ and $B=(h-j)/r\ge0$. For $x\in[N]$ let
$$E_x=[Ax,(A+1)x]\times[B(R-x),(B+1)(R-x)]\subset\mathbb R^2,$$
a rectangle of area $x(R-x)$.

Let $x<y$ with $y\equiv x\pmod r$, and put $d=(y-x)/r\ge1$ and $a=x-id$, so that $y=a+jd$.
- First sides: the left ends satisfy $Ax\le Ay$ and the right ends $(A+1)x<(A+1)y$. The overlap therefore has length $((A+1)x-Ay)_+=(x-id)_+=a_+$.
- Second sides: since $R-y<R-x$, the overlap has length $((B+1)(R-y)-B(R-x))_+=(R-y-(h-j)d)_+=(R-a-hd)_+$.

So $|E_x\cap E_y|=a_+(R-a-hd)_+$. Since $a$ and $R-a-hd$ are integers, this is positive exactly when $a\ge1$ and $a+hd\le N$, that is, when $(a,d)$ is a progression of $[N]$, and then it equals $W(a,d)$. Conversely, each progression $(a,d)$ arises from exactly one such pair, namely $x=a+id$, $y=a+jd$.

For each residue $b$ modulo $r$, expanding a square gives
$$0\le\int_{\mathbb R^2}\Big(\sum_{x\equiv b}f(x)\mathbf 1_{E_x}\Big)^2=\sum_{x\equiv b}x(R-x)+2\sum_{\substack{x<y\\x\equiv y\equiv b}}f(x)f(y)\,|E_x\cap E_y|.$$
Summing over $b$ gives $0\le H+2\sum_{(a,d)}W(a,d)f(a+id)f(a+jd)$. Since $f^2=1$, we have $\sum_{i<j}2f(a+id)f(a+jd)=S(a,d)^2-k$. Summing over the $\binom k2$ pairs $(i,j)$ therefore gives $0\le\binom k2H+\sum W\,(S^2-k)$. This is the first claim. For (1), divide by $T$ and bound the weighted mean of $S^2$ by its maximum. ∎

**Lemma 2.** $T/H\ge (N+3)/(4h)-1$.

*Proof.* Let $F(n)=\binom{n+2}3$ for $n\ge1$ and $F(n)=0$ for $n\le0$.
- For fixed $d$, put $M=N-hd$. Then $\sum_{a=1}^{M}a(M+1-a)=F(M)$. Hence $T=\sum_{d\ge1}F(N-hd)$ and $T+H=\sum_{d\ge0}F(N-hd)$.
- $F$ is nondecreasing, so $hF(N-hd)\ge\sum_{n=N-hd-h+1}^{N-hd}F(n)$. These blocks of $h$ consecutive integers, for $d=0,1,\dots$, cover $\{1,\dots,N\}$.
- Hence $h(T+H)\ge\sum_{n=1}^NF(n)=\binom{N+3}4$. Dividing by $hH$ gives the claim. ∎

**Corollary 3.** If $N+3>4h$, then $\max S^2\ \ge\ k-\dfrac{2kh^2}{N+3-4h}$.

*Proof.* By Lemma 2, $H/T\le 4h/(N+3-4h)$, and $\binom k2\cdot4h=2kh^2$. Insert this in (1). ∎

**Theorem 4.** Let $k\ge2$ and let $\ell$ be real with $0<\ell\le k$.
- If $k$ is odd and $\ell\le1$, then $N(k,\ell)=k$.
- Otherwise, let $s$ be the largest integer with $s\equiv k\pmod 2$ and $s<\ell$. Then $0\le s\le k-2$. If moreover $s^2<k$, then
$$N(k,\ell)\ \le\ N_0:=4(k-1)+\Big\lceil\frac{2k(k-1)^2}{k-s^2}\Big\rceil. \tag{2}$$

*Proof.* If $k$ is odd, every sum $S$ is odd, so $|S|\ge1\ge\ell$ for every progression. The interval $[k]$ contains a progression and $[k-1]$ contains none.

Otherwise, put $X=2kh^2/(k-s^2)$. Then $N_0\ge k$ and $N_0+3-4h=3+\lceil X\rceil>X$. Take any $f$ on $[N_0]$. Corollary 3 gives $\max S^2>k-(k-s^2)=s^2$, so some $|S|>s$. Every sum $S$ has the parity of $k$, so $|S|\ge s+2$, and $s+2\ge\ell$ by the maximality of $s$. ∎

**Corollary 5.**
1. For fixed $0<c<1$: $N(k,c\sqrt k)\le \dfrac{2(k-1)^2}{1-c^2}+4k-3$. Indeed, $s<c\sqrt k$ gives $k-s^2>(1-c^2)k$.
2. $N(k,\sqrt k)\le 2k(k-1)^2+4(k-1)$. Indeed, $s<\sqrt k$ gives $s^2\le k-1$.
3. For odd $k\ge3$: $N(k,2)\le 2k^2+2k-4$ (take $s=1$). For odd primes $p$, the colouring in Section 1 of [paper.pdf](paper.pdf) gives $N(p,2)\ge p^2-p+2$; that lower bound is due to Goss and to Lystad (see the README). Hence
$$p^2-p+2\ \le\ N(p,2)\ \le\ 2p^2+2p-4 .$$
For even $k$, parity gives $N(k,2)=N(k,1)=2^t(k-1)+1\le k^2-k+1$, where $2^t\,\|\,k$.

Part 3 settles the order of growth of $N(p,2)$ over the primes. The constant is not settled. On the forum it is conjectured that $N(k,2)\le k^2$, and that $N(p,2)=p^2-p+2$ for primes $p\ge11$.

**Remarks.**
1. *Comparison with the paper.* The hypothesis $\ell\le1+\sqrt{k/20}$ of Theorems 1–2 of [paper.pdf](paper.pdf) implies $\ell<\sqrt k$ for $k\ge2$, and then $k/(k-s^2)$ is bounded by an absolute constant. So Theorem 4 gives $O(k^2)$ in that range, against $7k^{5/2}$ and $C_\delta k^{2+\delta}$ in the paper. The weights $W$ vanish linearly at both ends of $[N]$, so no boundary term appears. This replaces the cut-off functions, Taylor expansions and bootstrap of the paper.
2. *Why weights are needed.* For even $k$, repeat the block of $k/2$ entries $+1$ followed by $k/2$ entries $-1$. Every window of $k$ consecutive integers then has sum $0$, yet a window of length $k/2$ can have sum $k/2$. So bounds on the full progressions alone do not control the truncated progressions that cross the ends of $[N]$. The sharp cut-off $f\mathbf 1_{[N]}$ pays for exactly these.
3. *Limit of the method.* The right side of (1) is always less than $k$. So Proposition 1 can at best force $|S|>s$ with $s^2<k$: the method stops at $\ell\approx\sqrt k$. Part 2 of Corollary 5 has the same order $O(k^3)$ as the bound that Z. Hunter announced on the forum (1 April 2026) for $N(k,c\sqrt k)$ with some $c>0$.
4. *Novelty.* In a search on 3–4 December 2026 (erdosproblems page and forum, arXiv, Zenodo, GitHub), we found no upper bound below $O(k^3)$ for $\ell\ge2$. No priority is claimed: we have not seen Hunter's announced note.

## 2. The linear threshold: setting from the OpenAI preprint

By definition $|S|=k$ exactly when the progression is monochromatic, so $N(k,k)$ is the two-colour van der Waerden number $W(k)$. The preprint
OpenAI, *Quantitative superexponential bounds for van der Waerden numbers*, 23 September 2026 ([PDF](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026/paper.pdf), cited below as [OAI])
proves $W(k)>k^{10^{-5}k}$ for all $k\ge K_0$ (its Theorem 1.1). If that is correct, an exponential bound fails at $c=1$. Erdős's question for fixed $c<1$ remains open.

From [OAI, §2] we use the following, for $k$ above an absolute threshold:
- the parameters $c=10^{-5}$, $\gamma=1/100$ and $D=\lceil k^{1/10}\rceil$;
- a prime power $q$ with $k^{ck/D}\le q\le 2k^2k^{ck/D}$, so that $\log q=O(k^{9/10}\log k)$ and $q^D\ge k^{ck}$;
- an integer $\lambda$ coprime to $q$, the group $G=\mathbb Z/q^D\mathbb Z$, and the homomorphisms $y_i(n)=\lambda n/q^i \bmod 1$ for $1\le i\le D$;
- the centred representatives $\tilde y(n)\in[-1/2,1/2)^D$;
- the label $L(n)$, which records the cells of the two coordinate meshes containing $x(n)$ and $y(n)$;
- an outer colouring $c_0(n)=c_*(L(n))$, a function of the label;
- the key $\kappa(n)=\big(V\text{-box of }y(n),\ \lfloor q^2\|\tilde y(n)\|_2^2\rfloor\big)$.

A progression is $n_j=n_0+jd$, $0\le j<k$, with $d\ne0$ in $G$. Every nonzero element of $G$ has order greater than $k$, so the $k$ terms are distinct. A progression in an interval $[N]$ with $N\le q^D$ is such a progression.

Facts used:
- **(F1)** [OAI, Lemma 3.2] The number $T_{\rm glob}$ of label words $(L(n_j))_{j<k}$ satisfies $\log T_{\rm glob}=O(k^{3/10}\log k)$. A label word determines the $V$-boxes and the outer bits $c_0(n_j)$.
- **(F2)** [OAI, Theorem 5.5] Every progression has at least $\gamma k$ positions of each outer bit, or satisfies $\tilde y(n_j)=A+jB$ for some $A,B\in\mathbb R^D$ (it is *affine*).
- **(F3)** [OAI, Lemma 6.1] Every key occurs at most four times along a progression.
- **(F4)** [OAI, Lemma 3.1] Take $L$ affine hyperplanes in $\mathbb R^e$, with $e\ge1$. The number of realized sign vectors in $\{-,0,+\}^L$ is at most $(e+1)^2(L+1)^e$. This holds even on a subset of $\mathbb R^e$.

*Caveat.* [OAI] is a preprint. We checked that the statements above are as used here, and we read the proofs of Lemmas 3.1, 3.2, 5.1, 6.1 and 6.2. We did not check the proof of Theorem 5.5, which uses Section 4 of [OAI]. Section 3 below depends on (F1), (F3) and (F4), and Section 5 also on (F2).

## 3. Progressions of low carry rank

For a progression, put $u=\tilde y(n_0)$ and $v=\tilde y(d)$, both in $[-1/2,1/2)^D$. Since $y$ is a homomorphism,
$$\tilde y(n_j)=u+jv-m_j,\qquad (m_j)_i=\lfloor u_i+jv_i+\tfrac12\rfloor\in\mathbb Z.$$
The *carry rank* of the progression is $t=\dim_{\mathbb R}\operatorname{span}\{m_0,\dots,m_{k-1}\}\le D$. An affine progression has $t\le1$: there $u=A$ and $m_j=j(v-B)$.

The *signature* of a progression is the word $\big(c_0(n_j),\kappa(n_j)\big)_{j<k}$. Let $T_{\le t}$ be the number of signatures of progressions of carry rank at most $t$.

**Proposition 6.** $\log\max(1,T_{\le t})\le\log T_{\rm glob}+O(D\log k)+O\big((1+t)\log(kDq)\big)$.

*Proof.* The signature is determined by the label word, which gives the boxes and the outer bits by (F1), together with the band word $(\lfloor q^2\|\tilde y(n_j)\|^2\rfloor)_{j<k}$. We bound the number of band words.

1. *Carry words.* In coordinate $i$, $m_{j,i}$ is determined by comparing $u_i+jv_i\in[-k/2,k/2)$ with $z-\tfrac12$ for integers $|z|\le k$. That is at most $3k^2$ lines in the plane of $(u_i,v_i)$. By (F4) with $e=2$, at most $9(3k^2+1)^2=O(k^4)$ carry words occur per coordinate, hence $\exp(O(D\log k))$ vector carry words.
2. *Band words for a fixed carry word.* Fix a carry word of rank $t'\le t$ and a basis $b_1,\dots,b_{t'}$ of its span. Each $m_j=\sum_s c_{j,s}b_s$ has known coefficients. Then
$$\|u+jv-m_j\|^2=\|u\|^2+2j\langle u,v\rangle+j^2\|v\|^2-2\sum_s c_{j,s}\big(\langle u,b_s\rangle+j\langle v,b_s\rangle\big)+\|m_j\|^2$$
is affine in the $e=3+2t'$ unknowns $\|u\|^2$, $\langle u,v\rangle$, $\|v\|^2$, $\langle u,b_s\rangle$ and $\langle v,b_s\rangle$.
3. *Counting.* Since $0\le q^2\|\tilde y\|^2\le Dq^2/4$, the band at $j$ is determined by comparisons with the integers $0,\dots,\lfloor Dq^2/4\rfloor+1$. That is at most $L=k(Dq^2+2)$ hyperplanes in all. By (F4), at most $(e+1)^2(L+1)^e$ band words occur. Here we let the $e$ unknowns vary freely, which only overcounts. Since $t'\le t\le D$, the logarithm is $O((1+t)\log(kDq))$.

Multiplying the three counts proves the claim. ∎

With $t_k=\lfloor k^{1/10}/(\log k)^2\rfloor$, the right side is $o(k)$: the three terms are $O(k^{3/10}\log k)$, $O(k^{1/10}\log k)$ and $O(k/\log k)$.

**Proposition 7.** Fix $0<p\le1/2$. Give each key an independent bit $E_\kappa\sim\mathrm{Bernoulli}(p)$, and colour $C(n)=c_0(n)+E_{\kappa(n)}\bmod 2$. With probability $1-o(1)$ as $k\to\infty$, every progression of carry rank at most $t_k$, every affine progression included, has at least $pk/8$ terms of each colour.

*Proof.*
1. *One signature.* Fix a signature and a colour $b$. Keep the first occurrence of each distinct key: by (F3) there are $s\ge k/4$ of them. The colours at these positions are independent, and each equals $b$ with probability $p$ or $1-p$, hence at least $p$. The number $X$ of them coloured $b$ therefore has mean $\mu\ge ps\ge pk/4$.
2. *Chernoff.* The Chernoff bound gives $\Pr[X<pk/8]\le\Pr[X\le\mu/2]\le e^{-\mu/8}\le e^{-pk/32}$.
3. *Union bound.* The event depends only on the signature, so a union bound over both colours and the $T_{\le t_k}=e^{o(k)}$ signatures gives probability at most $2e^{o(k)-pk/32}=o(1)$. ∎

This holds for one fixed $p$, so the fraction $p/8$ of each colour is fixed. It says nothing about progressions of high carry rank. In particular it gives no lower bound for $N(k,ck)$.

## 4. High carry rank persists on positive fractions

**Proposition 8.** For all large $k$ there is a progression in $G$ with the following property. For every $J\subseteq\{0,\dots,k-1\}$ and every $j_0\in J$,
$$\dim\operatorname{span}\{m_j:j\in J\}\ \ge\ \frac{|J|}{\lceil k/(D+1)\rceil}-1,\qquad \dim\operatorname{span}\{m_j-m_{j_0}:j\in J\}\ \ge\ \frac{|J|}{\lceil k/(D+1)\rceil}-2 .$$
Hence, for fixed $\eta>0$ and $k$ large, every $J$ with $|J|\ge\eta k$ has rank at least $\eta(D+1)/2-2>t_k$, even after re-anchoring at any of its points.

*Proof.*
1. *Targets.* Put $\tau_i=\lfloor ik/(D+1)\rfloor$ for $1\le i\le D$. These are distinct integers in $[1,k-1]$ for large $k$. The targets are
$$u^*_i=\tfrac12-\frac{2\tau_i-1}{2k}\in\Big[-\tfrac12+\tfrac{3}{2k},\ \tfrac12-\tfrac1{2k}\Big],\qquad v^*_i=\tfrac1k .$$
Then $u^*_i+jv^*_i=\tfrac12+(j-\tau_i+\tfrac12)/k$. For $0\le j<k$ this lies in $(-\tfrac12,\tfrac32)$, at distance at least $1/(2k)$ from $\tfrac12+\mathbb Z$, and it is at least $\tfrac12$ exactly when $j\ge\tau_i$.
2. *Realization in $G$.* Given targets $z_1,\dots,z_D$, take the residue $\lambda n\bmod q^D$ whose base-$q$ digit in position $i-1$ is $\lfloor q\{z_i\}\rfloor$, for $1\le i\le D$. This fixes all $D$ digits, and $n$ exists because $\lambda$ is invertible modulo $q^D$. In $y_i(n)=(\lambda n\bmod q^D)/q^i\bmod1$, the digits in positions below $i-1$ contribute less than $1/q$. So $y_i(n)$ lies in $[\lfloor q\{z_i\}\rfloor/q,(\lfloor q\{z_i\}\rfloor+1)/q)$, as does $\{z_i\}$, and their circle distance is less than $1/q$. The targets $u^*,v^*$ lie at distance more than $1/q$ from the cut $\pm\tfrac12$ once $q>2k$, so their centred representatives also differ by less than $1/q$.
3. *The progression.* Realize $n_0$ from $u^*$ and $d$ from $v^*$. Since $q>k$, every digit $\lfloor q/k\rfloor$ of $d$ is nonzero, so $d\ne0$.
4. *Carries.* For large $k$ we have $q\ge k^{ck/D}>2k^2$, so $|(u_i+jv_i)-(u^*_i+jv^*_i)|<k/q<1/(2k)$. Hence $m_{j,i}=\lfloor u^*_i+jv^*_i+\tfrac12\rfloor=\mathbf 1[j\ge\tau_i]$.
5. *Rank.* Since $\tau_1<\dots<\tau_D$, the vectors $m_j$ are the $D+1$ vectors $(1,\dots,1,0,\dots,0)$, from $0$ up to the all-ones vector. Each occurs for at most $\lceil k/(D+1)\rceil$ consecutive $j$. The $D$ nonzero ones are linearly independent. A set $J$ therefore meets at least $|J|/\lceil k/(D+1)\rceil$ distinct vectors, at most one of them zero, which gives the first bound. Subtracting $m_{j_0}$ lowers the rank by at most one.
6. *Last claim.* We have $\lceil k/(D+1)\rceil\le 2k/(D+1)$, and $t_k\le D/(\log k)^2$. ∎

So the progressions of high carry rank cannot all be reduced to Proposition 6 by keeping a fixed fraction of their positions. This is an obstruction to that counting strategy only. It does not show that such progressions lose balance after the flips.

## 5. An open sufficient condition

**Lemma 9.** Suppose that, for some fixed $\eta>0$ and infinitely many $k$, there is a colouring of $[N_k]$ in which every $k$-progression has at least $\eta k$ terms of each colour, with $(\log N_k)/k\to\infty$. Then for every $c\in(1-2\eta,1)$ and every $C$, $N(k,ck)>C^k$ for infinitely many $k$. So the answer to "is $N(k,ck)\le C^k$?" is negative for such $c$.

*Proof.* Every sum satisfies $|S|\le k-2\eta k<ck$, so $N(k,ck)>N_k$. ∎

The construction of Sections 2–3, with $N_k=q^D$ (so $(\log N_k)/k\ge c\log k\to\infty$), would meet this condition if the following were true.

**Open condition (W).** There is an absolute $A$ with the following property. For all large $k$ and each bit $b$, one can assign to every non-affine progression a set $W_b$ of $m=\lceil\gamma k/4\rceil$ distinct keys, each occurring at a position of outer bit $b$, such that at most $e^{Ak}$ distinct sets $W_b$ arise. Such sets exist by (F2) and (F3); the condition concerns their number.

*Why (W) would suffice (assuming (F1)–(F4)).* Let $p>0$ be a constant small in terms of $A$ and $\gamma$.
1. If fewer than $m/2$ keys of $W_b$ are flipped, at least $m/2\ge\gamma k/8$ positions have final colour $b$.
2. Having at least $m/2$ of them flipped has probability at most $\binom m{\lceil m/2\rceil}p^{m/2}\le(2\sqrt p)^m$.
3. A union bound over $2e^{Ak}$ sets costs at most $2\exp\big(Ak+\tfrac{\gamma k}4\log(2\sqrt p)\big)=o(1)$ once $\log(2\sqrt p)<-4A/\gamma$.
4. Affine progressions are handled by Proposition 7, and every progression in $[q^D]$ is one of the two kinds by (F2).

This gives $\eta=\min(p,\gamma)/8$. A union bound over all $q^{2D}=k^{\Theta(k)}$ progressions does not work with a constant $p$, which is why a bound like (W) is needed.

Condition (W) is not proved here. A possible start is to choose the keys of $W_b$ from many distinct label boxes, using the affine structure inside each box [OAI, Lemma 5.1].

## Checks

`python3 scripts/gram_carry_rank.py` checks, in exact arithmetic:
- the rectangle overlaps and the second-moment inequality of Proposition 1 for every $f$ with $N\le11$;
- Lemma 2 and the arithmetic of Theorem 4 for $k\le2000$;
- the carry construction of Proposition 8 for $k=97$, $D=9$, $q=65537$, including the rank bounds on random index sets.

`--wrong` divides the negative term of Proposition 1 by 4 and uses $q=2k$ in Proposition 8; both checks then fail.
