module
public import QuasiDefs

@[expose] public section

namespace TotalExtremality
open Finset SimpleGraph Equality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complete structural classification for connected nontrivial graphs. -/
theorem classification (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 1 < Fintype.card V) :
    G.totalDominationNumber = G.annihilationNumber + 1 ↔
      (EdgeCactus G ∧ CactusForm G univ) ∨ PureOneTheta G :=
  all_graphs_iff h hn

/-- The noncactus case has no attachments or additional edges. -/
theorem outside_cacti (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hc : ¬ EdgeCactus G) :
    G.totalDominationNumber = G.annihilationNumber + 1 ↔ PureOneTheta G :=
  outside_cacti_iff h hc

/-- The question following Theorem 1.2 of Hua, Hua, Klavžar and Xu.
At most one pruning step is needed. -/
theorem quasi_trees (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hq : NontrivialQuasi G) :
    G.totalDominationNumber = G.annihilationNumber + 1 ↔
      OneRingForm G ∨ PureOneTheta G :=
  quasi_iff h hq

/-- Exact numerical values on the exceptional noncactus family. -/
theorem theta_values (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (hp : PureOneTheta G) :
    G.edgeFinset.card = Fintype.card V + 1 ∧
    2 * G.totalDominationNumber = G.edgeFinset.card + 1 ∧
    2 * G.annihilationNumber + 1 = G.edgeFinset.card :=
  by
    have he := Theta.sufficient h hp
    obtain ⟨T,hu,hv,hm⟩ := hp
    have hs : T.verts = univ := eq_univ_iff_forall.mpr (fun v => Theta.mem_verts.mpr (hv v))
    have hn := T.order
    have ha := annihilation_edge_bound h (by omega)
    have hg := (sharp_iff h hn).mp he
    have hl := T.no_leaf hs
    have hc := T.card
    rw [hs,card_univ] at hc
    unfold Theta.size at hc
    have h₀ := hu 0
    have h₁ := hu 1
    have h₂ := hu 2
    omega

omit [DecidableEq V] in
/-- The cactus and theta alternatives are disjoint even before counting. -/
theorem subgraph_obstruction (G : SimpleGraph V) :
    EdgeCactus G ↔ ¬ Nonempty (Theta G) :=
  cactus_theta

end TotalExtremality
