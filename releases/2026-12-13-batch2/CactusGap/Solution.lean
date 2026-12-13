module
public import XSharp

@[expose] public section

namespace CactusGap
open SimpleGraph Finset CGap

/-- The local rules always terminate in a certificate; trees and bare cycles are allowed. -/
theorem reduce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hc : EdgeCactus G) :
    ∃ z L, Paint G univ (fun _ => .two) z L :=
  color (hc.separated hG) (joined_univ hG) _

/-- Yue et al. Problem 5.1, cactus part. Any completed reduction gives this test. -/
theorem class_51 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hc : EdgeCactus G)
    (hn : 2 ≤ Fintype.card V)
    {z : ℕ} {L : ℕ → ℕ} (h : Paint G univ (fun _ => .two) z L) :
    G.kDominationNumber 2 ≤ G.annihilationNumber + 1 ↔ z ≤ L 3 + 2 :=
  (h.test (hc.separated hG) hG hn).1

/-- Yue et al. Problem 5.3, cactus part. Equality requires one further zero-loss test. -/
theorem class_53 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hc : EdgeCactus G)
    (hn : 2 ≤ Fintype.card V)
    {z : ℕ} {L : ℕ → ℕ} (h : Paint G univ (fun _ => .two) z L) :
    G.kDominationNumber 2 = G.annihilationNumber + 1 ↔
      z ≤ L 3 + 2 ∧ (L 3 ≤ z ∨ ∃ d, 2 ≤ d ∧ d ≤ Fintype.card V ∧ d ≠ 3 ∧ L d = 0) :=
  (h.test (hc.separated hG) hG hn).2.1

/-- Order-invariant net scores at every cap, including the variable hot count at cap three. -/
theorem score {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hc : EdgeCactus G)
    {z : ℕ} {L : ℕ → ℕ} (h : Paint G univ (fun _ => .two) z L)
    (d : ℕ) (hd : 2 ≤ d) :
    (∑ v, min (G.degree v) d) + L d = G.edgeFinset.card +
      d*(Fintype.card V - G.kDominationNumber 2) + 1 + (if d=3 then z else 0) :=
  by
    obtain ⟨p,hp,he⟩ := h.original (hc.separated hG)
    rw [show Fintype.card V - G.kDominationNumber 2 = p by omega]
    exact he d hd

/-- Exact gap of each cactus failing the additive-one inequality. -/
theorem excess {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hc : EdgeCactus G)
    (hn : 2 ≤ Fintype.card V)
    {z : ℕ} {L : ℕ → ℕ} (h : Paint G univ (fun _ => .two) z L)
    (hf : L 3 + 3 ≤ z) :
    G.kDominationNumber 2 = G.annihilationNumber + 1 + (z - L 3)/3 :=
  (h.test (hc.separated hG) hG hn).2.2.1 hf

/-- Count only cycles of length 1 mod 3 with at most one vertex of degree two. -/
theorem rare_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) (hc : EdgeCactus G)
    (hn : 2 ≤ Fintype.card V) :
    G.kDominationNumber 2 ≤ G.annihilationNumber + 1 + (rare G).card/3 :=
  by
    obtain ⟨z,L,h⟩ := reduce G hG hc
    have hs := hc.separated hG
    have := (h.test hs hG hn).2.2.2
    have := h.count hs
    omega

/-- Sharpness for every prescribed number of qualifying cycles, including zero. -/
theorem rare_sharp (c : ℕ) :
    ∃ (G : SimpleGraph (Fin (6*c+2))) (_ : DecidableRel G.Adj),
      G.Connected ∧ EdgeCactus G ∧ G.edgeFinset.card = 7*c+1 ∧ (rare G).card = c ∧
      G.kDominationNumber 2 = G.annihilationNumber + 1 + c/3 :=
  ⟨Gap.Chain.graph c,inferInstance,Gap.Chain.connected c,Gap.Chain.cactus c,
    Gap.Chain.edges c,Gap.Chain.exact_count c,Gap.Chain.sharp c⟩

end CactusGap

