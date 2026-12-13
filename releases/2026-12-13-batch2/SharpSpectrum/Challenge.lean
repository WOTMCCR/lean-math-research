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

namespace Equality

/-- Feasible degree profiles of sharp connected graphs of order at least
three. Inputs are order, degree sum, number of ones and number of threes. -/
def DegreeShape (n s l t : ℕ) : Prop :=
  (s = 2*n ∧ l = 0 ∧ n%4 ≠ 0) ∨
  (s = 2*n+2 ∧ l = 0 ∧ n%4 = 2 ∧ 10 ≤ n ∧ t = 2) ∨
  ∃ r d : ℕ, s+2 = 2*(n+r) ∧ 2 ≤ l+r ∧ n = 3*l+7*r+4*d ∧ r ≤ t

def NumericShape (n m l : ℕ) : Prop :=
  (m = n ∧ l = 0 ∧ n%4 ≠ 0) ∨
  (m = n+1 ∧ l = 0 ∧ n%4 = 2 ∧ 10 ≤ n) ∨
  ∃ r d : ℕ, m+1 = n+r ∧ 2 ≤ l+r ∧ n = 3*l+7*r+4*d

def RankShape (n r : ℕ) : Prop :=
  (r = 0 ∧ 6 ≤ n ∧ n ≠ 7 ∧ n ≠ 8 ∧ n ≠ 11) ∨
  (r = 1 ∧ n ≠ 4 ∧ n ≠ 8 ∧ n ≠ 12) ∨
  (r = 2 ∧ n = 10) ∨
  (2 ≤ r ∧ 7*r ≤ n ∧ n ≠ 7*r+1 ∧ n ≠ 7*r+2 ∧ n ≠ 7*r+5)

def topRank (n : ℕ) : ℕ :=
  n/7 - if n%7 = 1 ∨ n%7 = 2 ∨ n%7 = 5 then 1 else 0

end Equality

namespace SharpSpectrum
open SimpleGraph Equality Finset

/-- Which multisets occur as full degree sequences of sharp graphs?
No prior graphicality assumption. Repeated entries are counted with multiplicity. -/
theorem degree_sequence (D : Multiset ℕ) (hn : 2 < D.card) :
    (∃ (G : SimpleGraph (Fin D.card)) (_ : DecidableRel G.Adj),
      G.Connected ∧ degreeMultiset G = D ∧
        G.totalDominationNumber = G.annihilationNumber+1) ↔
    (∀ k ∈ D, 0 < k) ∧ DegreeShape D.card D.sum (D.count 1) (D.count 3) :=
  by sorry

/-- Complete joint spectrum of order, size and leaf count. -/
theorem parameters (n m l : ℕ) (hn : 2 < n) :
    (∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card = m ∧
      (univ.filter (fun x => G.degree x = 1)).card = l ∧
      G.totalDominationNumber = G.annihilationNumber + 1) ↔ NumericShape n m l :=
  by sorry

/-- All feasible edge counts at a fixed order. -/
theorem sizes (n m : ℕ) (hn : 2 < n) :
    (∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card = m ∧
      G.totalDominationNumber = G.annihilationNumber + 1) ↔
    ∃ r, m+1 = n+r ∧ RankShape n r :=
  by sorry

/-- Largest size including the defects in three residue classes modulo seven. -/
theorem maximum (n : ℕ) (hn : 10 < n) :
    (∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.Connected ∧
      G.totalDominationNumber = G.annihilationNumber + 1 ∧
      G.edgeFinset.card + 1 = n + topRank n) ∧
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      G.totalDominationNumber = G.annihilationNumber + 1 →
      G.edgeFinset.card + 1 ≤ n + topRank n :=
  by sorry

/-- Written on the Wall II, Conjecture 299, in its original order range. -/
theorem wowii299 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.Connected) (hn : 2 < Fintype.card V) :
    G.totalDominationNumber ≤ G.annihilationNumber +
      (univ.filter (fun x => G.degree x = 2)).card :=
  by sorry

end SharpSpectrum
