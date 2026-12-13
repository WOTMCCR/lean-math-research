/-
Copyright 2025-2026 The Formal Conjectures Authors.
Reassembled definitions from FormalConjecturesForMathlib/Combinatorics/SimpleGraph
at 8d74a57aadafa82413b97f04af34c2b363427eef. Apache-2.0; see LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Multiset.Interval
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace SimpleGraph

variable {α : Type*} {G : SimpleGraph α} [Fintype α] [DecidableEq α]

/-- A set `D` is a total dominating set if every vertex is adjacent to a vertex
in `D`. -/
def IsTotalDominating (G : SimpleGraph α) (D : Set α) : Prop :=
  ∀ v, ∃ w ∈ D, G.Adj v w

/-- An `n`-total dominating set is a total dominating set with `n` vertices. -/
@[mk_iff]
structure IsTotalNDominatingSet (n : ℕ) (D : Finset α) : Prop where
  isTotalDominating : G.IsTotalDominating D
  card_eq : D.card = n

/-- The total domination number of `G`. -/
noncomputable def totalDominationNumber (G : SimpleGraph α) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}

/-- The multiset of degrees of a graph. -/
def degreeMultiset (G : SimpleGraph α) [DecidableRel G.Adj] : Multiset ℕ :=
  Finset.univ.val.map fun v => G.degree v

/-- The annihilation number of a graph. This is the largest number of degrees that can be added
together without going over the total number of edges of that graph. -/
def annihilationNumber (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  -- Calculate the limit: The number of edges (Sum of degrees / 2)
  letI limit := G.edgeFinset.card

  -- The set of all multisets of degrees that sum to less than or equal to `limit`
  Finset.Iic (degreeMultiset G)
    |>.filter (fun S ↦ Multiset.sum S ≤ limit)
    |>.sup Multiset.card

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture298

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/--
WOWII [Conjecture 298](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le A(G) + \chi_{C_4}(G),$$
where $\gamma_t(G)$ is the total domination number, $A(G)$ is the annihilation number, and
$\chi_{C_4}(G)$ is $1$ if $G$ contains no $4$-cycle (induced or not) and $0$ otherwise.
-/
theorem conjecture298 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) :
    G.totalDominationNumber ≤ G.annihilationNumber +
      if ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a then 0 else 1 :=
  by sorry

/-- The total domination–annihilation conjecture for every connected nontrivial graph,
including the two-vertex graph. No degree or cycle hypotheses. -/
theorem total_domination_annihilation (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hn : 1 < Fintype.card α) :
    G.totalDominationNumber ≤ G.annihilationNumber + 1 :=
  by sorry

/-- A degree-weighted estimate. A leaf has degree exactly one. -/
theorem weighted_domination (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hn : 2 < Fintype.card α) :
    6 * G.totalDominationNumber ≤ 3 * Fintype.card α +
      2 * (Finset.univ.filter fun v => G.degree v = 1).card +
      (Finset.univ.filter fun v => G.degree v = 2).card :=
  by sorry

/-- A mixed transversal bound: each pair costs two units, each larger constraint one.
Duplicate indexed constraints are allowed. -/
theorem mixed_transversal {V ι : Type*} [DecidableEq V] (X : Finset V) (I : Finset ι)
    (f : ι → Finset V) (h : ∀ i ∈ I, f i ⊆ X ∧ 2 ≤ (f i).card) :
    ∃ D : Finset V, D ⊆ X ∧ (∀ i ∈ I, ∃ x ∈ D, x ∈ f i) ∧
      6 * D.card ≤ 2 * X.card + ∑ i ∈ I, if (f i).card = 2 then 2 else 1 :=
  by sorry

end WrittenOnTheWallII.GraphConjecture298
