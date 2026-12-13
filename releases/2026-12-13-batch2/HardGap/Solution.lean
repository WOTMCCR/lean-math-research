module
public import HProfile
public import HUpper
public import HAnn
public import HSparse
public import HGeo

@[expose] public section

namespace HardGap
open Finset SimpleGraph HG HG.Mask

/-- Quantitative transformation, even with repeated input sets. -/
theorem transfer (P : Input) (k : ℕ) :
    (graph P k).kDominationNumber 2 = tips P k + 2*tiles P + tau P ∧
    (graph P k).annihilationNumber + 1 = tips P k + 2*tiles P + k :=
  ⟨exact_g P k,exact_a P k⟩

/-- The two recognition conditions are exact threshold and exact-value hitting set. -/
theorem recognition (P : Input) (k : ℕ) :
    ((graph P k).kDominationNumber 2 ≤ (graph P k).annihilationNumber + 1 ↔ tau P ≤ k) ∧
    ((graph P k).kDominationNumber 2 = (graph P k).annihilationNumber + 1 ↔ tau P = k) := by
  rw [exact_g,exact_a]
  omega

/-- Output order, size, connectedness, bipartition, radius bound and the rank-two sparsity bound. -/
theorem shape (P : Input) (k : ℕ) :
    Fintype.card (Node P k) = tips P k + (P.n+3*k) + P.m + 4*tiles P + 1 ∧
    (graph P k).edgeFinset.card + 3 = tips P k + 3*(2*tiles P + k) ∧
    (graph P k).Connected ∧ bipartite (graph P k) ∧ centered (graph P k) Node.hub ∧
    ((∀ j, (P.line j).card = 2) → sparse (graph P k)) :=
  ⟨order P k,edges P k,conn P k,colors P k,center P k,degen k⟩

/-- Every source size admits labels, and only pairs are needed to encode the clique number. -/
theorem coding (n : ℕ) :
    Nonempty (Labels n) ∧
    ∀ (L : Labels n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ j, ((encode L G).line j).card = 2) ∧ tau (encode L G) + width G = n+2 :=
  ⟨labels n,fun L G _ => ⟨exactly_two L G,transform L G⟩⟩

/-- The transformed graph's degree multiset is independent of the source adjacency relation. -/
theorem common_profile {n : ℕ} (L : Labels n) (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (k : ℕ) :
    (graph (encode L G) k).degreeMultiset = (graph (encode L H) k).degreeMultiset :=
  same_degrees L G H k

/-- A fixed-order, fixed-threshold CLIQUE / EXACT CLIQUE reduction to the two tests. -/
theorem from_clique {n : ℕ} (L : Labels n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (r : ℕ) (hr : r ≤ n) :
    let J := graph (encode L G) (n+2-r)
    J.kDominationNumber 2 + width G = J.annihilationNumber + 1 + r ∧
    (J.kDominationNumber 2 ≤ J.annihilationNumber + 1 ↔ r ≤ width G) ∧
    (J.kDominationNumber 2 = J.annihilationNumber + 1 ↔ r = width G) := by
  dsimp only
  rw [exact_g,exact_a]
  have := transform L G
  omega

end HardGap
