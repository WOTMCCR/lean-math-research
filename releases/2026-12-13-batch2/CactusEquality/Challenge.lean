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

open Finset SimpleGraph

variable {V : Type*}

/-- Neighbour indices on a cyclic list of length n. -/
def right (n i : ℕ) : ℕ := if i + 1 < n then i+1 else 0
def left (n i : ℕ) : ℕ := if i = 0 then n-1 else i-1

/-- An ordinary simple cycle listed once, without repeating the initial vertex.
The indexing function outside [0,n) is immaterial. Chords are not excluded. -/
structure Ring (G : SimpleGraph V) where
  n : ℕ
  vertex : ℕ → V
  size : 3 ≤ n
  inj : ∀ i < n, ∀ j < n, vertex i = vertex j → i = j
  edge : ∀ i < n, G.Adj (vertex i) (vertex (right n i))

variable [DecidableEq V] {G : SimpleGraph V}

/-- The vertex set of a simple cycle. -/
def Ring.verts (C : Ring G) : Finset V := (range C.n).image C.vertex

/-- The cycle has a neighbour outside itself at position i, within U. -/
def Ring.occupied (C : Ring G) (U : Finset V) (i : ℕ) : Prop :=
  ∃ x ∈ U, x ∉ C.verts ∧ G.Adj (C.vertex i) x

/-- Only the first cycle vertex has any external attachment in U. -/
def Ring.terminal (C : Ring G) (U : Finset V) : Prop :=
  C.verts ⊆ U ∧ C.occupied U 0 ∧
    ∀ i < C.n, i ≠ 0 → ¬ C.occupied U i

/-- Replace a terminal cycle by an edge, keeping the first two vertices. -/
def Ring.prune (C : Ring G) (U : Finset V) : Finset V :=
  insert (C.vertex 1) (insert (C.vertex 0) (U \ C.verts))

/-- A graph connected on an induced vertex set, in the cut formulation. -/
def Joined (G : SimpleGraph V) (U : Finset V) : Prop :=
  U.Nonempty ∧ ∀ S ⊆ U, S.Nonempty → (∃ v ∈ U, v ∉ S) →
    ∃ x ∈ S, ∃ y ∈ U, y ∉ S ∧ G.Adj x y

/-- Undirected edge membership, independent of the listing orientation. -/
def Ring.hasEdge (C : Ring G) (x y : V) : Prop :=
  ∃ i < C.n,
    (C.vertex i = x ∧ C.vertex (right C.n i) = y) ∨
    (C.vertex i = y ∧ C.vertex (right C.n i) = x)

/-- Two distinct simple cycles never share an edge. A cycle is identified
by its edge set, so different starts and orientations are immaterial. -/
def EdgeCactus (G : SimpleGraph V) : Prop :=
  ∀ C D : Ring G, (∃ x y, C.hasEdge x y ∧ D.hasEdge x y) →
    ∀ x y, C.hasEdge x y ↔ D.hasEdge x y

/-- A local certificate: each vertex sees exactly one marked vertex, every
leaf is marked, and no vertex of degree greater than two is marked. -/
def LeafCode (G : SimpleGraph V) [DecidableRel G.Adj] (U P : Finset V) : Prop :=
  P ⊆ U ∧
  (∀ x ∈ U, (P.filter (G.Adj x)).card = 1) ∧
  (∀ x ∈ U, (U.filter (G.Adj x)).card = 1 → x ∈ P) ∧
  (∀ x ∈ P, (U.filter (G.Adj x)).card ≤ 2)

/-- A description with only local tree labels, simple cycles and leaf
replacement. It does not mention either optimization invariant. -/
inductive CactusForm (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V → Prop
| tree {U : Finset V} (hj : Joined G U) (ha : ∀ C : Ring G, ¬C.verts ⊆ U)
    (P : Finset V) (hp : LeafCode G U P) : CactusForm G U
| cycle {U : Finset V} (C : Ring G) (h : C.verts = U) (hl : C.n % 4 ≠ 0) : CactusForm G U
| attach {U : Finset V} (C : Ring G) (ht : C.terminal U) (hl : C.n % 4 = 2)
    (rec : CactusForm G (C.prune U)) : CactusForm G U

end Equality

namespace Equality.Hexagons
open Finset SimpleGraph

set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

def row (i : Fin 11) : Finset (Fin 11) :=
  match i.val with
  | 0 => {1,5,6,10}
  | 1 => {0,2}
  | 2 => {1,3}
  | 3 => {2,4}
  | 4 => {3,5}
  | 5 => {0,4}
  | 6 => {0,7}
  | 7 => {6,8}
  | 8 => {7,9}
  | 9 => {8,10}
  | 10 => {0,9}
  | _ => ∅

def G : SimpleGraph (Fin 11) where
  Adj i j := j ∈ row i
  symm := ⟨show ∀ i j : Fin 11, j ∈ row i → i ∈ row j by decide⟩
  loopless := ⟨show ∀ i : Fin 11, i ∉ row i by decide⟩

instance : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (j ∈ row i))

end Equality.Hexagons

namespace CactusExtremality

open Finset SimpleGraph Equality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Bujtás and Jakovac (2019), Problem 5.1: an exact local characterization.
Cacti include trees. Neither optimization invariant occurs inside CactusForm. -/
theorem cactus (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 1 < Fintype.card V) (hc : EdgeCactus G) :
    G.totalDominationNumber = G.annihilationNumber + 1 ↔ CactusForm G univ :=
  by sorry

/-- Problem 5.2: no equality outside trees and the triangle. We use the
cycle-clique characterization of block graphs; a cycle excludes trees,
and order greater than three excludes the triangle. -/
theorem block_graph (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card V)
    (hb : ∀ u (p : G.Walk u u), p.IsCycle →
      ∀ x ∈ p.support, ∀ y ∈ p.support, x ≠ y → G.Adj x y)
    (hc : ∃ u, ∃ p : G.Walk u u, p.IsCycle) :
    G.totalDominationNumber ≤ G.annihilationNumber :=
  by sorry

/-- In fact a triangle in any connected graph of larger order suffices. -/
theorem triangle (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card V) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    G.totalDominationNumber ≤ G.annihilationNumber :=
  by sorry

/-- Reformulation of equality on every connected graph of order at least three. -/
theorem criterion (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card V) :
    G.totalDominationNumber = G.annihilationNumber + 1 ↔
      G.edgeFinset.card + (univ.filter fun v => G.degree v = 1).card <
      2 * G.totalDominationNumber :=
  by sorry

/-- Two hexagons meeting in a vertex: the example in the author draft and
Jakovac (2026) v2, not the different connector in the final 2019 paper. -/
theorem identified_hexagons : Hexagons.G.Connected ∧
    Hexagons.G.edgeFinset.card = 12 ∧ Hexagons.G.annihilationNumber = 6 ∧
    Hexagons.G.totalDominationNumber = 6 :=
  by sorry

end CactusExtremality
