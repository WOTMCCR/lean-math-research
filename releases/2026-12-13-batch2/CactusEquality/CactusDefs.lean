module
public import TotalDomain

@[expose] public section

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

/-- Separation characterization of a cactus: for each cycle, deleting its
edges separates all its vertices. Labels give the component of each vertex
after deletion. Cross-label edges must be precisely cycle edges. -/
def SeparatedCycles (G : SimpleGraph V) : Prop :=
  ∀ C : Ring G, ∃ tag : V → ℕ,
    (∀ x, tag x < C.n) ∧ (∀ i < C.n, tag (C.vertex i) = i) ∧
      ∀ x y, G.Adj x y → tag x ≠ tag y →
        x = C.vertex (tag x) ∧ y = C.vertex (tag y) ∧
          (tag y = left C.n (tag x) ∨ tag y = right C.n (tag x))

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

/-- A set that dominates every vertex of U by open adjacency, including its own members. -/
def AllSeen (G : SimpleGraph V) (U D : Finset V) : Prop :=
  D ⊆ U ∧ ∀ x ∈ U, ∃ y ∈ D, G.Adj x y

/-- Number of leaves in the induced graph on U. -/
def leafCount (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  (U.filter (fun v => (U.filter (G.Adj v)).card = 1)).card

/-- Trees at the tight total-domination threshold of Desormeaux, Haynes and
Henning. This is a tree-only condition, with no annihilation number. -/
def TightTree (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Prop :=
  Joined G U ∧ (∀ C : Ring G, ¬ C.verts ⊆ U) ∧
    ∀ D : Finset V, AllSeen G U D → U.card + leafCount G U ≤ 2*D.card

/-- Reduction to the known sharp-tree class. Every nontrivial reduction
turns an attached cycle of length 2 modulo 4 into a pendant edge. -/
inductive Reduction (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V → Prop
| tree {U} (h : TightTree G U) : Reduction G U
| cycle {U} (C : Ring G) (h : C.verts = U) (hl : C.n % 4 ≠ 0) : Reduction G U
| attach {U} (C : Ring G) (ht : C.terminal U) (hl : C.n % 4 = 2)
    (rec : Reduction G (C.prune U)) : Reduction G U

end Equality
