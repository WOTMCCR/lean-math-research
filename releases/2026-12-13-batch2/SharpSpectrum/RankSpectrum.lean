module
public import ProfileIff

@[expose] public section

namespace Equality
open SimpleGraph Finset Total

variable {n r m x : ℕ}

lemma coins (x : ℕ) :
    (∃ a b : ℕ, x = 3*a+4*b) ↔ x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 5 := by
  constructor
  · rintro ⟨a,b,h⟩;omega
  · rintro ⟨h₁,h₂,h₅⟩
    refine ⟨(x-4*(x%3))/3,x%3,?_⟩
    by_cases h : x%3 = 0
    · omega
    by_cases h' : x%3 = 1 <;> omega

def RankShape (n r : ℕ) : Prop :=
  (r = 0 ∧ 6 ≤ n ∧ n ≠ 7 ∧ n ≠ 8 ∧ n ≠ 11) ∨
  (r = 1 ∧ n ≠ 4 ∧ n ≠ 8 ∧ n ≠ 12) ∨
  (r = 2 ∧ n = 10) ∨
  (2 ≤ r ∧ 7*r ≤ n ∧ n ≠ 7*r+1 ∧ n ≠ 7*r+2 ∧ n ≠ 7*r+5)

lemma numerical_rank (hnonzero : 0 < n) : (∃ l, NumericShape n m l) ↔
    ∃ r, m+1 = n+r ∧ RankShape n r := by
  constructor
  · rintro ⟨l,⟨hm,_,hh⟩|⟨hm,_,hh,hb⟩|⟨r,d,he,hb,hc⟩⟩
    · exact ⟨1,by omega,.inr (.inl ⟨rfl,by omega⟩)⟩
    · refine ⟨2,by omega,.inr (.inr ?_)⟩
      omega
    · refine ⟨r,he,?_⟩
      by_cases hr : r = 0
      · exact .inl ⟨hr,by omega⟩
      by_cases hr' : r = 1
      · exact .inr (.inl ⟨hr',by omega⟩)
      exact .inr (.inr (.inr ⟨by omega,by omega⟩))
  · rintro ⟨r,he,⟨hr,hn,h₇,h₈,h₁⟩|⟨hr,h₄,h₈,h₁⟩|⟨hr,hn⟩|⟨hr,hn,h₁,h₂,h₅⟩⟩
    · obtain ⟨l,d,h⟩ := (coins (n-6)).mpr (by omega)
      exact ⟨l+2,.inr (.inr ⟨0,d,by omega,by omega,by omega⟩)⟩
    · by_cases h : n%4 = 0
      · have : n ≠ 0 := by omega
        exact ⟨3,.inr (.inr ⟨1,(n-16)/4,by omega,by omega,by omega⟩)⟩
      exact ⟨0,.inl ⟨by omega,rfl,h⟩⟩
    · exact ⟨0,.inr (.inl ⟨by omega,rfl,by omega,by omega⟩)⟩
    · obtain ⟨l,d,h⟩ := (coins (n-7*r)).mpr (by omega)
      exact ⟨l,.inr (.inr ⟨r,d,he,by omega,by omega⟩)⟩

theorem size_iff (hn : 2 < n) :
    (∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card = m ∧
      G.totalDominationNumber = G.annihilationNumber + 1) ↔
    ∃ r, m+1 = n+r ∧ RankShape n r := by
  rw [← numerical_rank (by omega)]
  constructor
  · rintro ⟨G,dec,hg,he,hs⟩
    exact ⟨(leaves G).card,(sharp_numeric_iff hn).mp ⟨G,dec,hg,he,rfl,hs⟩⟩
  · rintro ⟨l,h⟩
    obtain ⟨G,dec,hg,he,_,hs⟩ := (sharp_numeric_iff hn).mpr h
    exact ⟨G,dec,hg,he,hs⟩

def topRank (n : ℕ) : ℕ :=
  n/7 - if n%7 = 1 ∨ n%7 = 2 ∨ n%7 = 5 then 1 else 0

lemma rank_max (hn : 10 < n) : RankShape n (topRank n) ∧
    ∀ r, RankShape n r → r ≤ topRank n := by
  constructor
  · unfold RankShape topRank
    split_ifs <;> omega
  · intro r hr
    unfold RankShape at hr
    unfold topRank
    split_ifs <;> omega

theorem sharp_size_max (hn : 10 < n) :
    (∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), G.Connected ∧
      G.totalDominationNumber = G.annihilationNumber + 1 ∧
      G.edgeFinset.card + 1 = n + topRank n) ∧
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      G.totalDominationNumber = G.annihilationNumber + 1 →
      G.edgeFinset.card + 1 ≤ n + topRank n := by
  obtain ⟨ha,hmax⟩ := rank_max hn
  constructor
  · obtain ⟨G,dec,hg,hm,he⟩ := (size_iff (n:=n) (m:=n+topRank n-1) (by omega)).mpr
      ⟨_,by omega,ha⟩
    exact ⟨G,dec,hg,he,by omega⟩
  · intro G dec hg he
    obtain ⟨r,hm,hr⟩ := (size_iff (n:=n) (m:=G.edgeFinset.card) (by omega)).mp
      ⟨G,dec,hg,rfl,he⟩
    have := hmax r hr
    omega

end Equality
