module
public import GapDemand

@[expose] public section

namespace TwoDomination
open SimpleGraph Finset

/-- Sharp universal bound in cyclomatic rank for ordinary 2-domination. -/
theorem cyclomatic_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hn : 1 < Fintype.card V) :
    G.kDominationNumber 2 ≤ G.annihilationNumber + 1 +
      (G.edgeFinset.card + 1 - Fintype.card V) / 3 :=
  Gap.upper hG hn

/-- Exact attainment at every rank, including the tree case c = 0. -/
theorem attainment (c : ℕ) :
    ∃ (G : SimpleGraph (Fin (6*c+2))) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card = 7*c+1 ∧
      G.kDominationNumber 2 = 4*c+2 ∧
      G.annihilationNumber = (11*c+5)/3 ∧
      G.kDominationNumber 2 = G.annihilationNumber + 1 + c/3 :=
  ⟨Gap.Chain.graph c, inferInstance, Gap.Chain.complete c⟩

/-- Degree-excess bound, simultaneously for every integer cap d ≥ 2. -/
theorem degree_cap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (d : ℕ) (hd : 2 ≤ d) :
    Fintype.card V + d*G.kDominationNumber 2 ≤
      d*Fintype.card V + (∑ v, (G.degree v - d)) + 2 :=
  Gap.cap_bound hG hd

/-- Edge and leaf bound, independent of the cap. -/
theorem leaf_edge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hn : 1 < Fintype.card V) :
    2*G.kDominationNumber 2 ≤
      G.edgeFinset.card + (univ.filter (fun v => G.degree v = 1)).card + 1 :=
  Gap.edge_bound hG hn

/-- If a lowest-degree prefix of size a+1 has cutoff d ≥ 3, replace three by d. -/
theorem cutoff_refinement {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (S : Finset V) (d : ℕ) (hd : 3 ≤ d)
    (hl : ∀ x ∈ S, G.degree x ≤ d) (hh : ∀ x ∉ S, d ≤ G.degree x)
    (hk : S.card = G.annihilationNumber + 1) :
    d * G.kDominationNumber 2 + Fintype.card V ≤
      d * (G.annihilationNumber + 1) + G.edgeFinset.card + 1 :=
  Gap.high hG hd hl hh hk

end TwoDomination

