module
public import ChordRealization
public import GraftGrowth
public import DegreeConsequences

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {n l m r d : ℕ} {D : Multiset ℕ}

theorem sharp_degree_iff (hn : 2 < D.card) :
    (∃ (G : SimpleGraph (Fin D.card)) (_ : DecidableRel G.Adj),
      G.Connected ∧ degreeMultiset G = D ∧
        G.totalDominationNumber = G.annihilationNumber+1) ↔
    (∀ k ∈ D, 0 < k) ∧ DegreeShape D.card D.sum (D.count 1) (D.count 3) := by
  constructor
  · rintro ⟨G,dec,hg,hD,he⟩
    have hn' : 2 < Fintype.card (Fin D.card) := by rwa [Fintype.card_fin]
    obtain ⟨hc,hm,hl,ht⟩ := degree_data (G:=G)
    rw [hD] at hc hm hl ht
    constructor
    · intro k hk
      rw [← hD] at hk
      obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp hk
      exact positive hg (by omega) v
    · have hh := sharp_shape hg hn' he
      rw [Fintype.card_fin] at hh
      rw [hm,hl,ht]
      exact hh
  · rintro ⟨hp,hh⟩
    rcases hh with ⟨he,hl,ha⟩|⟨he,hl,ha,hb,ht⟩|⟨r,d,he,hb,hc,ht⟩
    · exact ⟨Belt.wheel hn,inferInstance,Belt.connected hn,
        (Belt.wheel_bag hn).trans (uniform_twos (no_ones hp hl) he).symm,Belt.realize hn ha⟩
    · exact ⟨Chord.graph hb,inferInstance,Chord.connected hb,
        (Chord.bag hb).trans (theta_bag hp hl he ht).symm,
        Theta.sufficient (Chord.connected hb) (Chord.pure hb ha)⟩
    · exact realize_fringed (Fintype.card_fin D.card).symm hp rfl he hb hc ht

def NumericShape (n m l : ℕ) : Prop :=
  (m = n ∧ l = 0 ∧ n%4 ≠ 0) ∨
  (m = n+1 ∧ l = 0 ∧ n%4 = 2 ∧ 10 ≤ n) ∨
  ∃ r d : ℕ, m+1 = n+r ∧ 2 ≤ l+r ∧ n = 3*l+7*r+4*d

def pathProfile (b : ℕ) : Multiset ℕ :=
  Multiset.replicate 2 2 + Multiset.replicate (b-2) 3

lemma pathProfile_spec {b : ℕ} (hb : 2 ≤ b) :
    (pathProfile b).card = b ∧ (pathProfile b).sum+2 = 3*b ∧
      (pathProfile b).count 1 = 0 ∧ ∀ k ∈ pathProfile b, 2 ≤ k := by
  refine ⟨?_,?_,?_,?_⟩
  · simp [pathProfile];omega
  · simp [pathProfile,Multiset.sum_replicate];omega
  · simp [pathProfile,Multiset.count_replicate]
  · intro k hk
    rcases Multiset.mem_add.mp hk with h|h <;> rw [(Multiset.mem_replicate.mp h).2];decide

lemma arithmetic_realization (he : m+1 = n+r) (hb : 2 ≤ l+r) (hc : n = 3*l+7*r+4*d) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card = m ∧ (leaves G).card = l ∧
      G.totalDominationNumber = G.annihilationNumber+1 := by
  let H := pathProfile (l+r)
  let E := H + fronds l r d
  obtain ⟨h₁,h₂,h₃,h₄⟩ := pathProfile_spec hb
  have hs : E.card = n := by unfold E H;rw [Multiset.card_add,card_buds];omega
  have hm : E.sum = 2*m := by
    unfold E H
    rw [Multiset.sum_add,sum_buds]
    omega
  have hl : E.count 1 = l := by
    unfold E H
    rw [Multiset.count_add,h₃,count_buds]
    simp [unitAt]
  have ht : r ≤ E.count 3 := by
    unfold E
    rw [Multiset.count_add,count_buds]
    simp [unitAt]
  have hp : ∀ k ∈ E, 0 < k := by
    intro k hk
    rcases Multiset.mem_add.mp hk with h|h
    · exact lt_of_lt_of_le (by decide : 0 < 2) (h₄ _ h)
    simp only [fronds,Multiset.mem_add,Multiset.mem_replicate] at h
    omega
  obtain ⟨G,dec,hg,hD,hg'⟩ := realize_fringed (V:=Fin n) (d:=d)
    (hs.trans (Fintype.card_fin n).symm) hp hl (by omega) hb (hs.trans hc) ht
  obtain ⟨_,hedge,htip,_⟩ := degree_data (G:=G)
  rw [hD] at hedge htip
  exact ⟨G,dec,hg,by omega,by omega,hg'⟩


theorem sharp_numeric_iff (hn : 2 < n) :
    (∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card = m ∧ (leaves G).card = l ∧
      G.totalDominationNumber = G.annihilationNumber + 1) ↔ NumericShape n m l := by
  constructor
  · rintro ⟨G,dec,hg,hm,hl,he⟩
    have hs := sharp_shape hg (by rwa [Fintype.card_fin]) he
    rw [Fintype.card_fin,hm,hl] at hs
    rcases hs with ⟨h₁,h₂,h₃⟩|⟨h₁,h₂,h₃,h₄,_⟩|⟨r,d,h₁,h₂,h₃,_⟩
    · exact .inl ⟨by omega,h₂,h₃⟩
    · exact .inr (.inl ⟨by omega,h₂,h₃,h₄⟩)
    · exact .inr (.inr ⟨r,d,by omega,h₂,h₃⟩)
  · rintro (⟨hm,hl,hn'⟩|⟨hm,hl,ha,hb⟩|⟨r,d,ha,hb,hc⟩)
    · obtain ⟨_,he,hL,_⟩ := degree_data (G:=Belt.wheel hn)
      rw [Belt.wheel_bag,Multiset.sum_replicate,smul_eq_mul] at he
      rw [Belt.wheel_bag,Multiset.count_replicate] at hL
      simp at hL
      exact ⟨_,_,Belt.connected hn,by omega,by omega,Belt.realize hn hn'⟩
    · obtain ⟨_,_,hL,_⟩ := degree_data (G:=Chord.graph hb)
      rw [Chord.bag,Multiset.count_add,Multiset.count_replicate,Multiset.count_replicate] at hL
      simp at hL
      exact ⟨_,_,Chord.connected hb,(Chord.edge_card hb).trans hm.symm,by omega,
        Theta.sufficient (Chord.connected hb) (Chord.pure hb ha)⟩
    · exact arithmetic_realization ha hb hc

theorem orders_iff (hn : 2 < n) :
    (∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.totalDominationNumber = G.annihilationNumber + 1) ↔ n ≠ 4 ∧ n ≠ 8 := by
  constructor
  · rintro ⟨G,dec,hg,he⟩
    have h := sharp_orders hg (by rwa [Fintype.card_fin]) he
    rwa [Fintype.card_fin] at h
  · rintro ⟨h₄,h₈⟩
    by_cases h : n%4 = 0
    · obtain ⟨G,dec,hg,_,_,he⟩ := arithmetic_realization (l:=4) (r:=0)
        (d:=(n-12)/4) (m:=n-1) (n:=n) (by omega) (by decide) (by omega)
      exact ⟨G,dec,hg,he⟩
    · exact ⟨_,_,Belt.connected hn,Belt.realize hn h⟩

end Equality
