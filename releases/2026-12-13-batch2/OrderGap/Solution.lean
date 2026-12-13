module
public import OProfile

@[expose] public section

namespace TwoGapOrder
open SimpleGraph Finset

/-- Sharp envelope in the order of a connected graph, with no rank restriction. -/
theorem order_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hn : 1 < Fintype.card V) :
    18*G.kDominationNumber 2 ≤ 18*G.annihilationNumber + Fintype.card V + 16 :=
  Gap.Order.upper hG hn

/-- Simultaneous lower bounds on order, size and cycle rank at a prescribed gap. -/
theorem minimum_parameters {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hn : 1 < Fintype.card V)
    (r : ℕ) (hg : G.annihilationNumber + 1 + r ≤ G.kDominationNumber 2) :
    18*r+2 ≤ Fintype.card V ∧ 21*r+1 ≤ G.edgeFinset.card ∧
      3*r ≤ G.edgeFinset.card + 1 - Fintype.card V :=
  Gap.Order.cost hG hn hg

/-- A single graph attains the three minima for every r. -/
theorem joint_attainment (r : ℕ) :
    ∃ (G : SimpleGraph (Fin (18*r+2))) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card = 21*r+1 ∧ G.kDominationNumber 2 = 12*r+2 ∧
      G.annihilationNumber = 11*r+1 ∧ G.kDominationNumber 2 = G.annihilationNumber + 1 + r :=
  Gap.Order.realize r

/-- A graph with all three upper budgets and at least the requested gap exists iff. -/
theorem budget_iff (N M C r : ℕ) :
    (∃ n : ℕ, 2 ≤ n ∧ n ≤ N ∧
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.Connected ∧ G.edgeFinset.card ≤ M ∧ G.edgeFinset.card + 1 - n ≤ C ∧
        G.annihilationNumber + 1 + r ≤ G.kDominationNumber 2) ↔
    18*r+2 ≤ N ∧ 21*r+1 ≤ M ∧ 3*r ≤ C :=
  Gap.Order.joint N M C r

/-- A marked induced-subgraph packing lemma, allowing arbitrary labels above the degrees. -/
theorem critical_capacity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (k : V → ℕ) (hk : ∀ v, G.degree v ≤ k v) :
    ∃ U : Finset V, (∀ v ∈ U, (U.filter (G.Adj v)).card + 2 ≤ k v) ∧
      14*(univ.filter (fun v => 3 ≤ k v)).card +
      9*(univ.filter (fun v => k v = 2)).card +
      4*(univ.filter (fun v => k v ≤ 1)).card ≤
      4*G.edgeFinset.card + 18*U.card + 4 :=
  Gap.Order.degree_capacity hG hk

end TwoGapOrder

