# Even-intersecting lattice paths (Shankar's Conjecture 4.1)

Source: U. Shankar, *Oddtown and eventown theorems for lattice paths*, [arXiv:2607.23117](https://arxiv.org/abs/2607.23117) (25 July 2026), Conjecture 4.1.

A family of NE lattice paths from $(0,0)$ to $(n,n)$ in which every two distinct paths share an even number of edges has at most $2^n$ members (Shankar, Theorem 1.4). For each noncrossing perfect matching $M$ of $[2n]$, the family $F_M$ of words $w \in \{E,N\}^{2n}$ with $w_a \ne w_b$ on every arc of $M$ attains the bound. **Conjecture 4.1:** these $C_n$ families are the only extremal ones.

**Status: work in progress (🚧).** A complete proof was found here and is sketched below. It has not yet been written up as a paper, and there is no Lean proof. The result had already been claimed by others before this work (see the last section). The Shankar case of the classification below is computer-checked for n ≤ 5, and the classification itself for m ≤ 8.

## Result

Words in $\{0,1\}^m$ are NE paths from the origin ($1 = N$). $B(x,y)$ is the number of common edges mod 2. A *system* on $L(m) = \{0,1\}^m$ is a set of disjoint classes such that:

- each class lies in one weight level;
- $B \equiv m$ inside a class ($x = y$ included);
- $B$ is constant between two classes.

Shankar's Lemma 2.3 gives $\sum |A|^2 \le 2^m$. Call a system *tight* when equality holds. An extremal family is exactly a tight system with one class and $m = 2n$.

**Theorem (classification of tight systems).** The tight systems on $L(m)$ are exactly the systems $S(M,U)$, where:

- $M$ is a noncrossing partial matching of $[m]$;
- the unmatched points $U$ lie under no arc;
- the classes are $\{w : w_a \ne w_b \text{ on every arc},\ w|_U = \varepsilon\}$ for $\varepsilon \in \{0,1\}^U$.

There are $\binom{m}{\lfloor m/2 \rfloor}$ of them. A single class forces $U = \emptyset$, so every extremal family is some $F_M$, and Conjecture 4.1 follows.

## Proof sketch

The proof is by induction on $m$, using the last-letter recursion of the paper.

1. **Appending a letter.** $B(uc, vc') = B(u,v) + [c = c'][\text{end}(u) = \text{end}(v)]$.
2. **Recursion.** Let $P_i^c = \{u : uc \in A_i\}$ and let $I$ be the set of $i$ for which both parts are nonempty. Define $G_0 = \{P_i^0\} \cup \{P_i^1 : i \in I\}$, and $G_1$ symmetrically.
   - Both are systems on $L(m-1)$.
   - $\sum |A|^2 \le \sum_{G_0} + \sum_{G_1}$, with equality iff $|P_i^0| = |P_i^1|$ for $i \in I$.
   - So a tight system gives tight $G_0$ and $G_1$.
3. **Merging lemma.** Let $S_0, S_1$ be tight systems on $L(k)$ with $B$ constant on $X \times Y$ for all $X \in S_0$, $Y \in S_1$. Then $S_0 = S_1$.
   - Proof: merge the connected components of the graph "$X$ meets $Y$". This gives a system whose sum of squares is at least $2^k$. Equality forces every component to be a single class of each system.
   - $G_0$ and $G_1$ always satisfy the hypothesis, so $G_0 = G_1$. By induction both are $S(M',U')$.
4. **Reduction to free coordinates.** On words satisfying $M'$, the value of $B$ equals the value of $B$ on the restriction to $U'$. So the problem becomes a tight system $P$ on $L(r+1)$, with $r = |U'|$, whose $G_0 = G_1$ consist of all singletons.
   - If $I = \emptyset$, then $m$ is a free point.
   - Otherwise the classes of $P$ are singletons $\{\gamma 0\}, \{\gamma 1\}$ and pairs $\{\varepsilon 0, \delta 1\}$ with $\operatorname{wt}\delta = \operatorname{wt}\varepsilon - 1$.
5. **Rigidity lemma (Lemma O).** For a pair, the edge set $R = E(\varepsilon 0) \triangle E(\delta 1)$ meets every $\gamma$ whose weight avoids $\{\operatorname{wt}\varepsilon, \operatorname{wt}\delta\}$ in an even number of edges. This forces one of two cases:
   - $\varepsilon = \varepsilon'1$ and $\delta = \varepsilon'0$;
   - $r$ is odd and $(\varepsilon,\delta) = (11(01)^{(r-3)/2}0,\ \text{complement})$.

   The proof combines two facts. First, a unit cell $C$ satisfies $|C \cap E(z)| \equiv [z \ni \mathrm{ll}(C)] + [z \ni \mathrm{ur}(C)]$. Second, corner flips give $\varphi_{s-1}(\lambda) = \varphi_{s+1}(\lambda)$ for $\varphi_t = 1_{H_\varepsilon(t)} + 1_{H_\delta(t)}$. Then split on the first letter where $\varepsilon$ and $\delta$ differ. The cases $r \le 4$ are checked exhaustively, and in fact the lemma is checked for $r \le 9$.
6. **Exclusion and propagation.**
   - The exceptional pair is incompatible with the adjacent-swap pair through a word of the same level ending in 1.
   - A level argument then shows that every word lies in a pair $\{\varepsilon'10, \varepsilon'01\}$.
   - Lifting back gives $S(M' \cup \{(\max U', m)\},\ U' \setminus \{\max U'\})$.

Still to do: a full write-up (`paper.tex`), and a careful check of step 2's disjointness argument, which the source paper only sketches.

## Scripts

| Script | What it checks | Result |
|---|---|---|
| `sat_extremal.py n` | SAT: no family of $2^n$ pairwise even paths outside the $F_M$ | UNSAT for n = 1..5. `--wrong` (half of the $F_M$ allowed) gives SAT |
| `tight_systems.py M` | tight systems from the recursion vs the systems $S(M,U)$ | equal for m ≤ 8 (also m = 9 in a separate run): 1, 2, 3, 6, 10, 20, 35, 70 (126); one-class 1, 2, 5, 14. `--wrong` (free points under arcs) differs from m = 4 |
| `rigidity_check.py R` | Lemma O for every pair with r ≤ R | holds for r ≤ 9. `--wrong` leaves no admissible pair |

Each script needs only Python 3, and `sat_extremal.py` also needs `python-sat`.

## Prior and independent work

- **D. Bhattacharjee**, *Even-intersecting families of lattice paths and the Catalan numbers*, [Zenodo 23281334](https://zenodo.org/records/23281334), 10 October 2026, claims a proof by the same classification of equality cases, with $\binom{m}{\lfloor m/2\rfloor}$ systems. His archive includes Lean kernel checks for n ≤ 3. A later version, *Catalan rigidity of even lattice paths* ([Zenodo 24091548](https://zenodo.org/records/24091548), 9 November 2026), and [Zenodo 24169702](https://zenodo.org/records/24169702) (12 November 2026) extend it.
- [FDmd233/catalan-lattice-path-classification](https://github.com/FDmd233/catalan-lattice-path-classification) (GitHub) proposes a similar argument (Dyck-prefix partitions, cross-rigidity) and states that it is not externally confirmed.
- The proof sketched here was found on 3 December 2026, before these records were seen. The merging lemma and the rigidity lemma are this work's route. We have not compared them in detail with the earlier arguments.
