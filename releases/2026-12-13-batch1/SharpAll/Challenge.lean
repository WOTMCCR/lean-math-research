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

namespace Equality
open Finset SimpleGraph
variable {V : Type*} {G : SimpleGraph V} {S : Finset V} {x y : V}

/-- A simple path with k edges, indexed at 0,…,k. -/
structure Spine (G : SimpleGraph V) (S : Finset V) (x y : V) where
  k : ℕ
  val : ℕ → V
  start : val 0 = x
  last : val k = y
  mem : ∀ i ≤ k, val i ∈ S
  inj : ∀ i ≤ k, ∀ j ≤ k, val i = val j → i = j
  edge : ∀ i < k, G.Adj (val i) (val (i+1))

def Spine.Internal (P : Spine G S x y) (z : V) : Prop :=
  ∃ i, 0 < i ∧ i < P.k ∧ P.val i = z

/-- Three positive-length simple paths from a to b, with no common
internal vertex and at most one length-one path. -/
structure Theta (G : SimpleGraph V) [Fintype V] where
  a : V
  b : V
  ne : a ≠ b
  arm : Fin 3 → Spine G univ a b
  apart : ∀ i j, i ≠ j → ∀ z, (arm i).Internal z → ¬(arm j).Internal z
  simple : ∀ i j, i ≠ j → 3 ≤ (arm i).k + (arm j).k

/-- In a simple theta the three sets of edges are disjoint. The edge
count condition therefore excludes every extra edge. -/
def PureOneTheta (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  ∃ T : Theta G,
    (∀ i, (T.arm i).k % 4 = 1) ∧
    (∀ v, v = T.a ∨ v = T.b ∨ ∃ i, (T.arm i).Internal v) ∧
    G.edgeFinset.card = (T.arm 0).k + (T.arm 1).k + (T.arm 2).k

/-- For connected G, G is not a tree, and deleting one vertex leaves
a connected acyclic induced graph. Meeting all rings means precisely
that none survives the deletion. -/
def NontrivialQuasi (G : SimpleGraph V) [Fintype V] [DecidableEq V] : Prop :=
  Nonempty (Ring G) ∧ ∃ z, Joined G (univ.erase z) ∧ ∀ C : Ring G, z ∈ C.verts

/-- The two unicyclic alternatives: a bare cycle not divisible by four,
or one terminal 2 mod 4 cycle reducing in one step to a leaf-coded tree. -/
def OneRingForm (G : SimpleGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] : Prop :=
  EdgeCactus G ∧
    ((∃ C : Ring G, C.verts = univ ∧ C.n % 4 ≠ 0) ∨
      ∃ C : Ring G, C.terminal univ ∧ C.n % 4 = 2 ∧
        (∀ D : Ring G, ¬ D.verts ⊆ C.prune univ) ∧
        ∃ P : Finset V, LeafCode G (C.prune univ) P)

end Equality

namespace TotalExtremality
open Finset SimpleGraph Equality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complete structural classification for connected nontrivial graphs. -/
theorem classification (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 1 < Fintype.card V) :
    G.totalDominationNumber = G.annihilationNumber + 1 ↔
      (EdgeCactus G ∧ CactusForm G univ) ∨ PureOneTheta G :=
  by sorry

/-- The noncactus case has no attachments or additional edges. -/
theorem outside_cacti (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hc : ¬ EdgeCactus G) :
    G.totalDominationNumber = G.annihilationNumber + 1 ↔ PureOneTheta G :=
  by sorry

/-- The question following Theorem 1.2 of Hua, Hua, Klavžar and Xu.
At most one pruning step is needed. -/
theorem quasi_trees (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hq : NontrivialQuasi G) :
    G.totalDominationNumber = G.annihilationNumber + 1 ↔
      OneRingForm G ∨ PureOneTheta G :=
  by sorry

/-- Exact numerical values on the exceptional noncactus family. -/
theorem theta_values (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hp : PureOneTheta G) :
    G.edgeFinset.card = Fintype.card V + 1 ∧
    2 * G.totalDominationNumber = G.edgeFinset.card + 1 ∧
    2 * G.annihilationNumber + 1 = G.edgeFinset.card :=
  by sorry

omit [DecidableEq V] in
/-- The cactus and theta alternatives are disjoint even before counting. -/
theorem subgraph_obstruction (G : SimpleGraph V) :
    EdgeCactus G ↔ ¬ Nonempty (Theta G) :=
  by sorry

end TotalExtremality
