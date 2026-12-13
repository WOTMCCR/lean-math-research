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

namespace ExactGap
open SimpleGraph Finset

/-- A one-unit downward jump at 21, 39, 57, ... . -/
theorem order_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    G.kDominationNumber 2 ≤ G.annihilationNumber +
      ((Fintype.card V+16)/18 - if 21 ≤ Fintype.card V ∧ Fintype.card V%18=3 then 1 else 0) :=
  by sorry

/-- An actual connected graph at every exact order, not just an upper budget. -/
theorem order_maximum (n : ℕ) (hn : 2 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.kDominationNumber 2 =
        G.annihilationNumber + ((n+16)/18 - if 21 ≤ n ∧ n%18=3 then 1 else 0) :=
  by sorry

/-- The sparsest witness at each permitted positive gap has exactly the requested gap. -/
theorem sparsest_witness (n r : ℕ) (hn : 18*r+2 ≤ n) (hs : r = 0 ∨ n ≠ 18*r+3) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card+1 = n+3*r+
        (if (r=0 ∧ n=3) ∨ (1 ≤ r ∧ n=18*r+4) then 1 else 0) ∧
      G.kDominationNumber 2 = G.annihilationNumber+1+r :=
  by sorry

/-- Sharp joint edge and cycle-rank budgets at fixed order. -/
theorem fixed_budget_iff (n M C r : ℕ) (hn : 2 ≤ n) :
    (∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card ≤ M ∧ G.edgeFinset.card+1-n ≤ C ∧
      G.annihilationNumber+1+r ≤ G.kDominationNumber 2) ↔
    (18*r+2 ≤ n ∧ (r = 0 ∨ n ≠ 18*r+3)) ∧
    n+3*r+(if (r=0 ∧ n=3) ∨ (1 ≤ r ∧ n=18*r+4) then 1 else 0) ≤ M+1 ∧
    3*r+(if (r=0 ∧ n=3) ∨ (1 ≤ r ∧ n=18*r+4) then 1 else 0) ≤ C :=
  by sorry

/-- Complete characterization at the minimum order and exclusion at the next order. -/
theorem minimal_graphs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (r : ℕ) (hr : 1 ≤ r) (hn : 2 ≤ Fintype.card V) (ho : Fintype.card V ≤ 18*r+3) :
    G.annihilationNumber+1+r ≤ G.kDominationNumber 2 ↔
    Fintype.card V = 18*r+2 ∧
    ∃ P : Finset (Finset V), P.card = 3*r ∧
      (∀ A ∈ P, A.card = 4 ∧ ∀ v ∈ A,
        G.degree v = 3 ∧ (A.filter (G.Adj v)).card = 2) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      (∀ v, (∀ A ∈ P, v ∉ A) → G.degree v = 1) :=
  by sorry

/-- The marked potential cannot be three. Exact equality is characterized by squares. -/
theorem marked_rigidity {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (k : V → ℕ) (hk : ∀ v, G.degree v ≤ k v) :
    (∀ U : Finset V, (∀ v ∈ U, (U.filter (G.Adj v)).card + 2 ≤ k v) →
      4*G.edgeFinset.card + 18*U.card + 3 ≤
      14*(univ.filter (fun v => 3 ≤ k v)).card +
      9*(univ.filter (fun v => k v = 2)).card +
      4*(univ.filter (fun v => k v ≤ 1)).card) ↔
    (∃ P : Finset (Finset V), G.edgeFinset.card+1 = Fintype.card V+P.card ∧
      (∀ A ∈ P, A.card = 4 ∧ ∀ v ∈ A, k v = 3 ∧ (A.filter (G.Adj v)).card = 2) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      (∀ v, (∀ A ∈ P, v ∉ A) → k v ≤ 1)) :=
  by sorry

end ExactGap
