module
public import RankSpectrum

@[expose] public section

namespace SharpSpectrum
open SimpleGraph Equality Finset

/-- Which multisets occur as full degree sequences of sharp graphs?
No prior graphicality assumption. Repeated entries are counted with multiplicity. -/
theorem degree_sequence (D : Multiset ℕ) (hn : 2 < D.card) :
    (∃ (G : SimpleGraph (Fin D.card)) (_ : DecidableRel G.Adj),
      G.Connected ∧ degreeMultiset G = D ∧
        G.totalDominationNumber = G.annihilationNumber+1) ↔
    (∀ k ∈ D, 0 < k) ∧ DegreeShape D.card D.sum (D.count 1) (D.count 3) :=
  sharp_degree_iff hn

/-- Complete joint spectrum of order, size and leaf count. -/
theorem parameters (n m l : ℕ) (hn : 2 < n) :
    (∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card = m ∧
      (univ.filter (fun x => G.degree x = 1)).card = l ∧
      G.totalDominationNumber = G.annihilationNumber + 1) ↔ NumericShape n m l :=
  sharp_numeric_iff hn

/-- All feasible edge counts at a fixed order. -/
theorem sizes (n m : ℕ) (hn : 2 < n) :
    (∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card = m ∧
      G.totalDominationNumber = G.annihilationNumber + 1) ↔
    ∃ r, m+1 = n+r ∧ RankShape n r :=
  size_iff hn

/-- Largest size including the defects in three residue classes modulo seven. -/
theorem maximum (n : ℕ) (hn : 10 < n) :
    (∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.Connected ∧
      G.totalDominationNumber = G.annihilationNumber + 1 ∧
      G.edgeFinset.card + 1 = n + topRank n) ∧
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      G.totalDominationNumber = G.annihilationNumber + 1 →
      G.edgeFinset.card + 1 ≤ n + topRank n :=
  sharp_size_max hn

/-- Written on the Wall II, Conjecture 299, in its original order range. -/
theorem wowii299 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.Connected) (hn : 2 < Fintype.card V) :
    G.totalDominationNumber ≤ G.annihilationNumber +
      (univ.filter (fun x => G.degree x = 2)).card :=
  conjecture299 h hn

end SharpSpectrum
