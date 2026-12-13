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

namespace TwoDomination
open SimpleGraph Finset

/-- Sharp universal bound in cyclomatic rank for ordinary 2-domination. -/
theorem cyclomatic_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hn : 1 < Fintype.card V) :
    G.kDominationNumber 2 ≤ G.annihilationNumber + 1 +
      (G.edgeFinset.card + 1 - Fintype.card V) / 3 :=
  by sorry

/-- Exact attainment at every rank, including the tree case c = 0. -/
theorem attainment (c : ℕ) :
    ∃ (G : SimpleGraph (Fin (6*c+2))) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card = 7*c+1 ∧
      G.kDominationNumber 2 = 4*c+2 ∧
      G.annihilationNumber = (11*c+5)/3 ∧
      G.kDominationNumber 2 = G.annihilationNumber + 1 + c/3 :=
  by sorry

/-- Degree-excess bound, simultaneously for every integer cap d ≥ 2. -/
theorem degree_cap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (d : ℕ) (hd : 2 ≤ d) :
    Fintype.card V + d*G.kDominationNumber 2 ≤
      d*Fintype.card V + (∑ v, (G.degree v - d)) + 2 :=
  by sorry

/-- Edge and leaf bound, independent of the cap. -/
theorem leaf_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hn : 1 < Fintype.card V) :
    2*G.kDominationNumber 2 ≤
      G.edgeFinset.card + (univ.filter (fun v => G.degree v = 1)).card + 1 :=
  by sorry

/-- If a lowest-degree prefix of size a+1 has cutoff d ≥ 3, replace three by d. -/
theorem cutoff_refinement {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (S : Finset V) (d : ℕ) (hd : 3 ≤ d)
    (hl : ∀ x ∈ S, G.degree x ≤ d) (hh : ∀ x ∉ S, d ≤ G.degree x)
    (hk : S.card = G.annihilationNumber + 1) :
    d * G.kDominationNumber 2 + Fintype.card V ≤
      d * (G.annihilationNumber + 1) + G.edgeFinset.card + 1 :=
  by sorry

end TwoDomination

