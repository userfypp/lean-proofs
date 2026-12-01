module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat

/-!
# Definitions from formal-conjectures

Verbatim copies of the definitions that
[formal-conjectures](https://github.com/google-deepmind/formal-conjectures) uses to state
TxGraffiti Conjecture 3 (`FormalConjectures/Arxiv/2507.17780/3.lean`), taken from
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/{Domination,Matching,Saturation}.lean`.
Only the definitions the statement needs are copied.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a dominating set for `G` if every vertex of `G` is either in
`D` or adjacent to a vertex of `D`. -/
def IsDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w

@[mk_iff]
structure IsNIndepDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isIndep : G.IsIndepSet D
  isDominating : G.IsDominating D
  card_eq : D.card = n

noncomputable def indepDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsNIndepDominatingSet n D}

def IsEdgeMatching (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ = e₂ ∨ ∀ v : α, ¬ (v ∈ e₁ ∧ v ∈ e₂)

def IsMaximalEdgeMatching (G : SimpleGraph α) (M : Finset (Sym2 α)) : Prop :=
  G.IsEdgeMatching M ∧
    ∀ e ∈ G.edgeSet, e ∉ M → ¬ G.IsEdgeMatching (insert e M)

/-- The *saturation number* `μ*(G)` (also called the lower matching number): the
minimum number of edges in a maximal matching of `G`. -/
noncomputable def saturationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ M : Finset (Sym2 α), G.IsMaximalEdgeMatching M ∧ M.card = n}

end SimpleGraph

namespace Txgraffiti3

/-- TxGraffiti Conjecture 3 as stated in formal-conjectures (`tx_graffiti_conjecture_3`,
marked `research open` there): every `r`-regular graph with `r ≥ 1` has
`i(G) ≤ μ*(G)`. -/
def Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : ℕ) (_hReg : ∀ v, G.degree v = r) (_hr : 1 ≤ r),
    G.indepDominationNumber ≤ G.saturationNumber

end Txgraffiti3

end
