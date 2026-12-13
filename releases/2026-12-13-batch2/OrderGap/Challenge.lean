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

/-- A set `D` is `k`-dominating for `G` if every vertex outside `D` has at least `k`
neighbours in `D`. -/
def IsKDominating (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) : Prop :=
  ∀ v ∉ D, k ≤ (D.filter (G.Adj v)).card

instance (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) (D : Finset α) :
    Decidable (G.IsKDominating k D) := by
  unfold IsKDominating; infer_instance

/-- The `k`-domination number of `G`: the minimum size of a `k`-dominating set. -/
noncomputable def kDominationNumber (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  sInf {n | ∃ D : Finset α, G.IsKDominating k D ∧ D.card = n}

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

namespace TwoGapOrder
open SimpleGraph Finset

/-- Sharp envelope in the order of a connected graph, with no rank restriction. -/
theorem order_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hn : 1 < Fintype.card V) :
    18*G.kDominationNumber 2 ≤ 18*G.annihilationNumber + Fintype.card V + 16 :=
  by sorry

/-- Simultaneous lower bounds on order, size and cycle rank at a prescribed gap. -/
theorem minimum_parameters {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hn : 1 < Fintype.card V)
    (r : ℕ) (hg : G.annihilationNumber + 1 + r ≤ G.kDominationNumber 2) :
    18*r+2 ≤ Fintype.card V ∧ 21*r+1 ≤ G.edgeFinset.card ∧
      3*r ≤ G.edgeFinset.card + 1 - Fintype.card V :=
  by sorry

/-- A single graph attains the three minima for every r. -/
theorem joint_attainment (r : ℕ) :
    ∃ (G : SimpleGraph (Fin (18*r+2))) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card = 21*r+1 ∧ G.kDominationNumber 2 = 12*r+2 ∧
      G.annihilationNumber = 11*r+1 ∧ G.kDominationNumber 2 = G.annihilationNumber + 1 + r :=
  by sorry

/-- A graph with all three upper budgets and at least the requested gap exists iff. -/
theorem budget_iff (N M C r : ℕ) :
    (∃ n : ℕ, 2 ≤ n ∧ n ≤ N ∧
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.Connected ∧ G.edgeFinset.card ≤ M ∧ G.edgeFinset.card + 1 - n ≤ C ∧
        G.annihilationNumber + 1 + r ≤ G.kDominationNumber 2) ↔
    18*r+2 ≤ N ∧ 21*r+1 ≤ M ∧ 3*r ≤ C :=
  by sorry

/-- A marked induced-subgraph packing lemma, allowing arbitrary labels above the degrees. -/
theorem critical_capacity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (k : V → ℕ) (hk : ∀ v, G.degree v ≤ k v) :
    ∃ U : Finset V, (∀ v ∈ U, (U.filter (G.Adj v)).card + 2 ≤ k v) ∧
      14*(univ.filter (fun v => 3 ≤ k v)).card +
      9*(univ.filter (fun v => k v = 2)).card +
      4*(univ.filter (fun v => k v ≤ 1)).card ≤
      4*G.edgeFinset.card + 18*U.card + 4 :=
  by sorry

end TwoGapOrder

