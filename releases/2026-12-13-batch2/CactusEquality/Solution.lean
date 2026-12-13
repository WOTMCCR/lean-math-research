module
public import CactusForms
public import Hexagons

@[expose] public section

namespace CactusExtremality

open Finset SimpleGraph Equality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Bujtás and Jakovac (2019), Problem 5.1: an exact local characterization.
Cacti include trees. Neither optimization invariant occurs inside CactusForm. -/
theorem cactus (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 1 < Fintype.card V) (hc : EdgeCactus G) :
    G.totalDominationNumber = G.annihilationNumber + 1 ↔ CactusForm G univ :=
  cactus_iff h hn hc

/-- Problem 5.2: no equality outside trees and the triangle. We use the
cycle-clique characterization of block graphs; a cycle excludes trees,
and order greater than three excludes the triangle. -/
theorem block_graph (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card V)
    (hb : ∀ u (p : G.Walk u u), p.IsCycle →
      ∀ x ∈ p.support, ∀ y ∈ p.support, x ≠ y → G.Adj x y)
    (hc : ∃ u, ∃ p : G.Walk u u, p.IsCycle) :
    G.totalDominationNumber ≤ G.annihilationNumber :=
  block_bound h hn hb hc

/-- In fact a triangle in any connected graph of larger order suffices. -/
theorem triangle (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card V) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    G.totalDominationNumber ≤ G.annihilationNumber :=
  triangle_bound h hn hab hbc hca

/-- Reformulation of equality on every connected graph of order at least three. -/
theorem criterion (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card V) :
    G.totalDominationNumber = G.annihilationNumber + 1 ↔
      G.edgeFinset.card + (univ.filter fun v => G.degree v = 1).card <
      2 * G.totalDominationNumber :=
  sharp_iff h hn

/-- Two hexagons meeting in a vertex: the example in the author draft and
Jakovac (2026) v2, not the different connector in the final 2019 paper. -/
theorem identified_hexagons : Hexagons.G.Connected ∧
    Hexagons.G.edgeFinset.card = 12 ∧ Hexagons.G.annihilationNumber = 6 ∧
    Hexagons.G.totalDominationNumber = 6 :=
  ⟨Hexagons.connected,Hexagons.exact_result⟩

end CactusExtremality
