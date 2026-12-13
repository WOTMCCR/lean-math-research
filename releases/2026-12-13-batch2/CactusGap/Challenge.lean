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

namespace CGap
open Finset SimpleGraph


/-- Ink on a remaining vertex: it must be retained, or needs two, one or zero
retained neighbors if omitted. -/
inductive Ink
| lock | two | one | free
deriving DecidableEq, Repr

def Ink.owed : Ink → ℕ
| .lock => 3
| .two => 2
| .one => 1
| .free => 0

/-- A detached block's signal is unconditional force, or 0/1/2 neighbors it can supply. -/
inductive Sig
| force | zero | one | pair
deriving DecidableEq, Repr

def applySig : Sig → Ink → Ink
| .force, _ => .lock
| _, .lock => .lock
| .zero, a => a
| .one, .two => .one
| _, _ => .free

def leafSig : Ink → Sig
| .lock | .two => .one
| .one => .force
| .free => .zero

def leafTick : Ink → ℕ
| .lock | .two => 0
| .one | .free => 1

/-- Capped charge of a vertex of current degree t. -/
def charge (d t : ℕ) : Ink → ℕ
| .lock => 1
| .two => min t d
| .one => min (t+1) d
| .free => d

/-- Boundary on one side of a path: the adjacent exterior vertex is present,
absent, or absent with the endpoint required to be present. -/
inductive Side
| lit | dark | fixed
deriving DecidableEq, Repr

def Side.lamp : Side → ℕ
| .lit => 1
| _ => 0

def single (a : Ink) (i j : Side) : ℕ :=
  if i ≠ .fixed ∧ j ≠ .fixed ∧ a.owed ≤ i.lamp+j.lamp then 1 else 0

def fitsLast (a : Ink) (j : Side) : Bool :=
  decide (j ≠ .fixed ∧ a.owed ≤ 1+j.lamp)

def requirePrev (a : Ink) (j : Side) : Side :=
  if a.owed ≤ j.lamp then .dark else .fixed

end CGap

namespace CGap

/-- Normalized two-boundary response with a pure-one color flag. -/
inductive Hue
| h0
| h1
| h2
| h3
| h4
| h5
| h6
| h7
| h8
| h9
| h10
| h11
| h12
| h13
| h14
| h15
| h16
| h17
| h18
| h19
| h20
| h21
| h22
| h23
| h24
| h25
| h26
| h27
| h28
| h29
deriving DecidableEq, Repr

def color4 {α : Type} : Ink → α → α → α → α → α
| .lock, a, _, _, _ => a
| .two, _, a, _, _ => a
| .one, _, _, a, _ => a
| .free, _, _, _, a => a

def beginHue : Ink → Hue
| .lock => .h0
| .two => .h1
| .one => .h2
| .free => .h3

def paint : Hue → Ink → Hue × ℕ
| .h0 => fun a => color4 a (.h0, 0) (.h4, 1) (.h5, 1) (.h5, 1)
| .h1 => fun a => color4 a (.h6, 0) (.h7, 0) (.h8, 0) (.h8, 0)
| .h2 => fun a => color4 a (.h9, 0) (.h10, 0) (.h11, 1) (.h12, 1)
| .h3 => fun a => color4 a (.h9, 0) (.h10, 0) (.h13, 1) (.h14, 1)
| .h4 => fun a => color4 a (.h0, 0) (.h0, 0) (.h0, 0) (.h0, 0)
| .h5 => fun a => color4 a (.h0, 0) (.h0, 0) (.h4, 1) (.h5, 1)
| .h6 => fun a => color4 a (.h6, 0) (.h15, 1) (.h16, 1) (.h16, 1)
| .h7 => fun a => color4 a (.h0, 0) (.h1, 1) (.h17, 1) (.h17, 1)
| .h8 => fun a => color4 a (.h0, 0) (.h1, 1) (.h18, 1) (.h5, 1)
| .h9 => fun a => color4 a (.h9, 0) (.h19, 1) (.h14, 1) (.h14, 1)
| .h10 => fun a => color4 a (.h0, 0) (.h20, 1) (.h3, 1) (.h3, 1)
| .h11 => fun a => color4 a (.h6, 0) (.h21, 0) (.h22, 0) (.h8, 0)
| .h12 => fun a => color4 a (.h6, 0) (.h21, 0) (.h23, 1) (.h16, 1)
| .h13 => fun a => color4 a (.h9, 0) (.h9, 0) (.h10, 0) (.h24, 0)
| .h14 => fun a => color4 a (.h9, 0) (.h9, 0) (.h19, 1) (.h14, 1)
| .h15 => fun a => color4 a (.h6, 0) (.h6, 0) (.h6, 0) (.h6, 0)
| .h16 => fun a => color4 a (.h6, 0) (.h6, 0) (.h15, 1) (.h16, 1)
| .h17 => fun a => color4 a (.h6, 0) (.h7, 0) (.h25, 1) (.h16, 1)
| .h18 => fun a => color4 a (.h0, 0) (.h0, 0) (.h1, 1) (.h17, 1)
| .h19 => fun a => color4 a (.h9, 0) (.h9, 0) (.h9, 0) (.h9, 0)
| .h20 => fun a => color4 a (.h9, 0) (.h10, 0) (.h24, 0) (.h24, 0)
| .h21 => fun a => color4 a (.h9, 0) (.h26, 1) (.h12, 1) (.h12, 1)
| .h22 => fun a => color4 a (.h0, 0) (.h1, 1) (.h2, 1) (.h3, 1)
| .h23 => fun a => color4 a (.h6, 0) (.h6, 0) (.h21, 0) (.h27, 0)
| .h24 => fun a => color4 a (.h0, 0) (.h20, 1) (.h28, 1) (.h5, 1)
| .h25 => fun a => color4 a (.h6, 0) (.h6, 0) (.h7, 0) (.h8, 0)
| .h26 => fun a => color4 a (.h6, 0) (.h21, 0) (.h27, 0) (.h27, 0)
| .h27 => fun a => color4 a (.h9, 0) (.h26, 1) (.h29, 1) (.h14, 1)
| .h28 => fun a => color4 a (.h0, 0) (.h0, 0) (.h20, 1) (.h3, 1)
| .h29 => fun a => color4 a (.h9, 0) (.h9, 0) (.h26, 1) (.h12, 1)

def Hue.info : Hue → Sig × ℕ
| .h0 => (.pair, 3)
| .h1 => (.force, 3)
| .h2 => (.force, 1)
| .h3 => (.zero, 3)
| .h4 => (.force, 3)
| .h5 => (.one, 3)
| .h6 => (.force, 3)
| .h7 => (.force, 3)
| .h8 => (.one, 3)
| .h9 => (.one, 3)
| .h10 => (.one, 3)
| .h11 => (.force, 2)
| .h12 => (.force, 3)
| .h13 => (.force, 3)
| .h14 => (.zero, 3)
| .h15 => (.force, 3)
| .h16 => (.force, 3)
| .h17 => (.force, 3)
| .h18 => (.force, 3)
| .h19 => (.force, 3)
| .h20 => (.force, 3)
| .h21 => (.force, 3)
| .h22 => (.zero, 0)
| .h23 => (.force, 3)
| .h24 => (.one, 3)
| .h25 => (.force, 3)
| .h26 => (.force, 3)
| .h27 => (.zero, 3)
| .h28 => (.zero, 3)
| .h29 => (.force, 3)

end CGap

namespace CGap
open Finset SimpleGraph


/-- Scan a nonempty word c 0,...,c n left-to-right. Coordinate one is
a finite color, coordinate two the number of emitted ticks. -/
def scan (c : ℕ → Ink) : ℕ → Hue × ℕ
| 0 => (beginHue (c 0), single (c 0) .lit .lit)
| n+1 =>
  let q := scan c n
  let r := paint q.1 (c (n+1))
  (r.1, q.2+r.2)

end CGap

namespace CGap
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


end CGap

namespace CGap
open Finset SimpleGraph


variable {V : Type*} [DecidableEq V]

/-- An allowable leaf elimination deletes x but keeps r. -/
def Thin (G : SimpleGraph V) (U : Finset V) (x r : V) : Prop :=
  x ∈ U ∧ r ∈ U ∧ G.Adj x r ∧ ∀ v ∈ U, G.Adj x v → v = r

/-- The cycle may be bare; only vertex zero can have neighbors in
the current graph outside of the cycle. -/
def LastRing {G : SimpleGraph V} (C : Ring G) (U : Finset V) : Prop :=
  C.verts ⊆ U ∧ ∀ i < C.n, i ≠ 0 → ¬ C.occupied U i

def Ring.tailAt {G : SimpleGraph V} (C : Ring G) (i : ℕ) : V := C.vertex (i+1)

def Ring.pathSet {G : SimpleGraph V} (C : Ring G) : Finset V :=
  (range (C.n-2+1)).image C.tailAt

def word {G : SimpleGraph V} (C : Ring G) (k : V → Ink) : ℕ → Ink :=
  fun i => k (C.tailAt i)

def turnRing {G : SimpleGraph V} (C : Ring G) (k : V → Ink) : Hue × ℕ :=
  scan (word C k) (C.n-2)

def repaint (k : V → Ink) (r : V) (s : Sig) : V → Ink :=
  fun v => if v = r then applySig s (k r) else k v

def newLeaf (k : V → Ink) (x r : V) : V → Ink := repaint k r (leafSig (k x))

def newRing {G : SimpleGraph V} (C : Ring G) (k : V → Ink) : V → Ink :=
  repaint k (C.vertex 0) (turnRing C k).1.info.1

def deg (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : V) : ℕ :=
  (U.filter (G.Adj v)).card

def mark {G : SimpleGraph V} (C : Ring G) (k : V → Ink) : ℕ :=
  if (turnRing C k).1.info.2 = 0 then 1 else 0

def leafLoss (t : ℕ) (a b : Ink) (d : ℕ) :=
  1 + d*leafTick a + charge d t (applySig (leafSig a) b) -
    (charge d 1 a + charge d (t+1) b)

def ringLoss {G : SimpleGraph V} (C : Ring G) (k : V → Ink) (t d : ℕ) :=
  let y := C.vertex 0
  C.n + d*(turnRing C k).2 + (if d = 3 then mark C k else 0) +
    charge d t (newRing C k y) -
    ((∑ v ∈ C.pathSet, charge d 2 (k v)) + charge d (t+2) (k y))

def lastLoss : Ink → ℕ
| .two | .free => 1
| .lock | .one => 0

/-- The graph reduction grammar. Output is hot-cycle count and the
function of nonnegative charges paid at each degree cap. No optimization
or reference to either invariant is in these rules. -/
inductive Paint (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset V → (V → Ink) → ℕ → (ℕ → ℕ) → Prop
| last (r : V) (k : V → Ink) : Paint G {r} k 0 (fun _ => lastLoss (k r))
| leaf {U : Finset V} {x r : V} {k : V → Ink} {b : ℕ} {L : ℕ → ℕ}
    (h : Thin G U x r)
    (next : Paint G (U.erase x) (newLeaf k x r) b L) :
    Paint G U k b (fun d => L d + leafLoss (deg G (U.erase x) r) (k x) (k r) d)
| ring {U : Finset V} {C : Ring G} {k : V → Ink} {b : ℕ} {L : ℕ → ℕ}
    (h : LastRing C U)
    (next : Paint G (U \ C.pathSet) (newRing C k) b L) :
    Paint G U k (b + mark C k)
      (fun d => L d + ringLoss C k (deg G (U \ C.pathSet) (C.vertex 0)) d)

variable [Fintype V]

/-- The intrinsic count uses cycle vertex sets, not oriented listings. -/
noncomputable def rare (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) := by
  classical
  exact univ.powerset.filter (fun S => ∃ C : Ring G, C.verts = S ∧ C.n%3 = 1 ∧
    ∃ z ∈ S, ∀ x ∈ S, x ≠ z → 3 ≤ G.degree x)

end CGap

namespace CactusGap
open SimpleGraph Finset CGap

/-- The local rules always terminate in a certificate; trees and bare cycles are allowed. -/
theorem reduce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hc : EdgeCactus G) :
    ∃ z L, Paint G univ (fun _ => .two) z L :=
  sorry

/-- Yue et al. Problem 5.1, cactus part. Any completed reduction gives this test. -/
theorem class_51 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hc : EdgeCactus G)
    (hn : 2 ≤ Fintype.card V)
    {z : ℕ} {L : ℕ → ℕ} (h : Paint G univ (fun _ => .two) z L) :
    G.kDominationNumber 2 ≤ G.annihilationNumber + 1 ↔ z ≤ L 3 + 2 :=
  sorry

/-- Yue et al. Problem 5.3, cactus part. Equality requires one further zero-loss test. -/
theorem class_53 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hc : EdgeCactus G)
    (hn : 2 ≤ Fintype.card V)
    {z : ℕ} {L : ℕ → ℕ} (h : Paint G univ (fun _ => .two) z L) :
    G.kDominationNumber 2 = G.annihilationNumber + 1 ↔
      z ≤ L 3 + 2 ∧ (L 3 ≤ z ∨ ∃ d, 2 ≤ d ∧ d ≤ Fintype.card V ∧ d ≠ 3 ∧ L d = 0) :=
  sorry

/-- Order-invariant net scores at every cap, including the variable hot count at cap three. -/
theorem score {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hc : EdgeCactus G)
    {z : ℕ} {L : ℕ → ℕ} (h : Paint G univ (fun _ => .two) z L)
    (d : ℕ) (hd : 2 ≤ d) :
    (∑ v, min (G.degree v) d) + L d = G.edgeFinset.card +
      d*(Fintype.card V - G.kDominationNumber 2) + 1 + (if d=3 then z else 0) :=
  sorry

/-- Exact gap of each cactus failing the additive-one inequality. -/
theorem excess {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hc : EdgeCactus G)
    (hn : 2 ≤ Fintype.card V)
    {z : ℕ} {L : ℕ → ℕ} (h : Paint G univ (fun _ => .two) z L)
    (hf : L 3 + 3 ≤ z) :
    G.kDominationNumber 2 = G.annihilationNumber + 1 + (z - L 3)/3 :=
  sorry

/-- Count only cycles of length 1 mod 3 with at most one vertex of degree two. -/
theorem rare_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hc : EdgeCactus G)
    (hn : 2 ≤ Fintype.card V) :
    G.kDominationNumber 2 ≤ G.annihilationNumber + 1 + (rare G).card/3 :=
  sorry

/-- Sharpness for every prescribed number of qualifying cycles, including zero. -/
theorem rare_sharp (c : ℕ) :
    ∃ (G : SimpleGraph (Fin (6*c+2))) (_ : DecidableRel G.Adj),
      G.Connected ∧ EdgeCactus G ∧ G.edgeFinset.card = 7*c+1 ∧ (rare G).card = c ∧
      G.kDominationNumber 2 = G.annihilationNumber + 1 + c/3 :=
  sorry

end CactusGap
