module
public import Weighted
public import Boundary
public import LowCut

@[expose] public section

namespace Total
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma large_degrees (hG : G.Connected) (hn : 2 < Fintype.card V) {S : Finset V}
    (hs : ∀ x ∈ S, ∀ y ∉ S, G.degree x ≤ G.degree y)
    (hhigh : ∃ x ∈ S, 2 < G.degree x)
    (hsize : S.card ≤ G.totalDominationNumber) :
    ∑ v ∈ S, G.degree v ≤ G.edgeFinset.card := by
  obtain ⟨x,hx,hₓ⟩ := hhigh
  obtain ⟨z,hz,hmax⟩ := exists_max_image S (fun v => G.degree v) ⟨x,hx⟩
  let d := G.degree z
  have hd : 3 ≤ d := hₓ.trans_le (hmax x hx)
  have hpoint (v : V) (_ : v ∈ univ) :
      d * weight G v ≤ 3*G.degree v + 6*(if v ∈ S then d-G.degree v else 0) := by
    have hp := positive hG (by omega) v
    unfold weight
    by_cases hv : v ∈ S
    · rw [ite_eq_left hv]
      split_ifs <;> omega
    · have hle : d ≤ G.degree v := hs z hz v hv
      rw [ite_eq_right hv]
      split_ifs <;> omega
  have hsum := sum_le_sum hpoint
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,filter_mem_eq_inter,
    univ_inter,G.sum_degrees_eq_twice_card_edges] at hsum
  have hbudget : (∑ v ∈ S, (d-G.degree v)) + (∑ v ∈ S, G.degree v) = S.card*d := by
    rw [← sum_add_distrib]
    exact sum_const_nat (fun v hv => Nat.sub_add_cancel (hmax v hv))
  have hdg := Nat.mul_le_mul_left d (weighted_total hG hn)
  have hdS := Nat.mul_le_mul_right d hsize
  have hmul : d * (6*G.totalDominationNumber) = 6*(G.totalDominationNumber*d) := by ring
  omega

theorem annihilation_from_boundary (hG : G.Connected) (hn : 2 < Fintype.card V) (t : ℕ)
    (hbound : 2*G.totalDominationNumber ≤ G.edgeFinset.card + (leaves G).card + 2*t) :
    G.totalDominationNumber ≤ G.annihilationNumber + t := by
  have hsize := domination_le_card hG (by omega)
  obtain ⟨S,hc,hs⟩ := least_degrees G
    (show G.totalDominationNumber - t ≤ Fintype.card V by omega)
  have hsum : ∑ v ∈ S, G.degree v ≤ G.edgeFinset.card := by
    by_cases h : ∀ v ∈ S, G.degree v ≤ 2
    · exact small_degrees hG hn hs h (by omega)
    · push Not at h
      exact large_degrees hG hn hs h (by omega)
  have := annihilation_of_subset G hsum
  omega

theorem plus_one (hG : G.Connected) (hn : 2 < Fintype.card V) :
    G.totalDominationNumber ≤ G.annihilationNumber + 1 :=
  annihilation_from_boundary hG hn 1 (general_boundary hG hn)

theorem with_square (hG : G.Connected) (hn : 2 < Fintype.card V)
    {a b c d : V} (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a) :
    G.totalDominationNumber ≤ G.annihilationNumber :=
  annihilation_from_boundary hG hn 0 (square_boundary hG hac had hbc hbd ab bc cd da)

end Total
