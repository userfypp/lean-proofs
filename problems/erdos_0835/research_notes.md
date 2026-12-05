# Erdős #835: structural research notes

**Status:** Work in progress, 4 December 2026. Written proofs below have not been formalized in Lean. No further value of k is excluded; no claim of novelty is made. Prepared with ChatGPT assistance.

## Setup and a useful cancellation identity

Assume P(k), with k >= 2. Write X = [2k], and let C_i be the family of k-sets of color i. As in `paper.tex`, every (k-1)-set belongs to exactly one block of each C_i. For any s-set T with s < k, double-count the (k-1)-sets containing T inside blocks of color i. Each such block contains k-s of these (k-1)-sets. Consequently the number of blocks containing T is independent of i and equals

$$\lambda_s=\frac{\binom{2k-s}{k-1-s}}{k-s}=\frac{\binom{2k-s}{k-s}}{k+1}.$$

The second equality follows from the factorial formula for binomial coefficients. In particular the total over all colors is (k+1) times this count.

Call a real function f on the k-sets balanced if its sum over the k-sets containing any (k-1)-set is zero. It then has zero sum over the k-sets containing any proper subset T of a k-set: sum the equations for all (k-1)-sets containing T and divide by k-|T|. For a fixed k-set A and T contained in A, inclusion-exclusion now gives

$$\sum_{B:\,A\cap B=T}f(B)=\sum_{T\subseteq R\subseteq A}(-1)^{|R|-|T|}\sum_{B\supseteq R}f(B)=(-1)^{k-|T|}f(A).$$

Only R=A survives. The first equality follows by expanding the requirement that B avoid each element of A outside T. This identity is used three ways below.

## 1. Complement symmetry and odd-graph covers

Take f(B) = 1 if B has color i, and 0 otherwise, minus 1/(k+1). This function is balanced since each (k-1)-set has one extension of color i among k+1 extensions. With T empty, the identity gives f(A^c)=(-1)^k f(A). For odd k >= 3, taking A of color i makes f(A^c)=-k/(k+1), impossible. For even k, the equality implies c(A^c)=c(A). Complement symmetry was already reported in the problem forum; the argument here is an elementary alternative proof, not a novelty claim.

Fix x in X. Define O_k as the graph on (k-1)-subsets of X minus x, with adjacency when disjoint. It is k-regular. For k >= 2, two distinct vertices have a common neighbor exactly when their intersection has size k-2: a common neighbor exists precisely when the complement of their union has at least k-1 elements.

For even k, P(k) is equivalent to a proper (k+1)-coloring of the square O_k^2, which joins vertices at distance one or two. In the forward direction, color U by c(U union {x}). A distance-two pair shares k-2 elements and its lifted pair shares k-1. For a disjoint pair U,V, the lifted U and the complement of the lifted V share k-1 elements; complement symmetry gives distinct colors. Conversely, assign to each k-set containing x the color of its (k-1)-set after deleting x, and to each other k-set the color of its complement. Adjacent k-sets both containing x give distance-two pairs; those both avoiding x reduce to that case by complementing; those on opposite sides give disjoint (k-1)-sets. This proves the equivalence. In fact the reverse implication works for any k >= 2.

Equivalently, O_k admits a locally bijective graph homomorphism to K_(k+1): each closed neighborhood is rainbow, and every vertex has exactly one neighbor of each other color. Edges between any two color classes form a perfect matching. The link between individual perfect codes in odd graphs and Steiner systems is classical; the simultaneous partition condition is the point of this formulation.

## 2. Obstruction to point permutations preserving every color

**Proposition.** Suppose P(k) holds, k >= 2, and a nonidentity permutation of X of prime order q preserves every color individually. Then q divides k and q divides (k/q + 1).

**Proof.** Write the permutation as m >= 1 cycles of length q and f fixed points, so mq+f=2k. A set consisting of full cycles, fixed points and one nonempty proper consecutive segment of a q-cycle is moved by exchanging precisely one element. Such a k-set cannot exist, because adjacent k-sets have different colors.

If f > 0, consider the possible number s of selected fixed points, in the interval max(0,k-mq+1) <= s <= min(f,k-1). This interval contains at least two consecutive integers: if mq <= k, its lower endpoint is k-mq+1 and upper endpoint k-1 (since f >= k), giving mq-1 integers, which is at least two except mq=2. In that exceptional case the interval is a singleton, s=k-1, and k-s=1 is not divisible by q=2. If mq > k, the lower endpoint is zero and the upper endpoint is at least one. Thus in every case an s can be chosen with 1 <= k-s <= mq-1 and q not dividing k-s. Write k-s=aq+r, 0<r<q; take a full cycles and a segment of length r in another cycle, plus s fixed points. This is the forbidden set. Hence f=0.

If q does not divide k, the same full-cycle and partial-cycle construction with s=0 is forbidden. Therefore q divides k.

Choose U invariant, consisting of k/q-1 full cycles (so |U|=k-q). Every color has exactly lambda_(k-q) blocks containing U. Each orbit of such blocks under the permutation has size 1 or q, and is monochromatic. The invariant blocks are obtained by adding one of the k/q+1 unused cycles to U. This is fewer than k+1, so at least one color contains no invariant block. For that color lambda_(k-q) is a multiple of q. Equality of the counts across all colors then implies the number of invariant blocks of each color is a multiple of q. Summing gives q | (k/q+1), as claimed.

For k=16, q=2 is the only possible prime divisor and fails the second condition. Thus any hypothetical coloring for k=16 has trivial point-permutation group fixing every color. Indeed any nontrivial finite group has an element of prime order (take a suitable power of any nonidentity element). This does not exclude color-permuting symmetries or asymmetric solutions. More generally, if every prime divisor of k fails the condition, the same conclusion holds. In particular, q^2 cannot divide k for an allowed q.

## 3. Two-color components

**Proposition.** In any valid coloring, every connected component H of the subgraph induced by any two colors i,j has at least 2^k vertices, and contains equally many vertices of the two colors. For even k it is closed under complementation.

**Proof.** Define f=+1 on vertices of color i in H, -1 on vertices of color j in H, and zero elsewhere. For each (k-1)-set U the two extensions of colors i,j are adjacent, hence either both in H or neither in H. Thus f is balanced. Taking a vertex A of H, the cancellation identity above proves that each of the 2^k disjoint classes of k-sets specified by A intersection B=T has nonzero signed sum, so each contains a vertex of H. For T empty the identity implies f(A^c)=(-1)^k f(A), proving complement closure and preservation of color when k is even. Summing f over all vertices gives zero by the balance identity for the empty proper subset, proving equality of the two parts.

This is a form of a standard minimum-volume bound for Steiner trades. A potential next step is to use compatibility of these trades for three or more colors; the component bound alone does not force a contradiction for k >= 16.

## 4. Audit and prior work

- The main reduction in `paper.tex` is sound. The nonexistence of S(4,5,15) and S(4,5,17) enters the Lean theorems as explicit external hypotheses, not as verified computations. No independent Lean build was performed for these notes.
- The remark on k=4 in `paper.tex` should say **one** derivation, not two: S(3,4,8) derives to S(2,3,7). A second derivation gives S(1,2,6). This does not affect the main theorem. The paper and its PDF are left unchanged pending a synchronized rebuild.
- [Problem statement](https://www.erdosproblems.com/835), [forum](https://www.erdosproblems.com/forum/thread/835), [formal-conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/835.lean), [Ma–Tang note](https://github.com/QuanyuTang/erdos-problem-835/blob/main/On_Problem_835.pdf).
- The [literature summary](https://erdosproblems.ai/wiki/problems/set_systems/E0835) records a 31 December 2025 constant-weight-code comment covering k=10,12 and a 21 May 2026 forum comment giving the same derived-design reduction; these predate the 26 November formal-conjectures PR. The same summary records complement symmetry in March and May 2026 and symmetry-based searches in September 2026. The direct forum could not be opened during this check; the dates are secondary-source attributions and should be checked against the original before updating the publication's priority claims.
- A broader prior-work search for the specific symmetry proposition remains incomplete. The present notes should not be advertised as original results until that search is finished.

## 5. Checks

Run `python3 problems/erdos_0835/scripts/check_structural.py`. The script tests the balanced-function identity on the valid k=2 coloring and on elementary signed trades, checks the cycle-count obstruction for small parameters, and rejects deliberately incorrect variants. It does not search for colorings at k=16 or prove nonexistence at any new k.
