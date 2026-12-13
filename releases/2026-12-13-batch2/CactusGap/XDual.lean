module
public import GapOrder

@[expose] public section
namespace CGap
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {p s d : ℕ}

lemma capped_small (t : Multiset ℕ) (d : ℕ) :
    (t.map (fun x => min x d)).sum ≤ d*t.card := by
  induction t using Multiset.induction_on with
  | empty => simp
  | @cons a t ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,mul_add,mul_one]
    omega

omit [DecidableEq V] in
lemma capped_upper (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    (∑ v, min (G.degree v) d) ≤ G.edgeFinset.card + d*(Fintype.card V - G.annihilationNumber) := by
  let A := (Finset.Iic (degreeMultiset G)).filter (fun t => t.sum ≤ G.edgeFinset.card)
  have hne : A.Nonempty := ⟨0,mem_filter.mpr ⟨Finset.mem_Iic.mpr (Multiset.zero_le _),by simp⟩⟩
  obtain ⟨t,ht,hc⟩ := exists_mem_eq_sup A hne Multiset.card
  obtain ⟨hm,hs⟩ := mem_filter.mp ht
  have ht' := Finset.mem_Iic.mp hm
  change t.sum ≤ G.edgeFinset.card at hs
  let u := degreeMultiset G - t
  have hu : u + t = degreeMultiset G := Multiset.sub_add_cancel ht'
  have he : u.card = Fintype.card V - G.annihilationNumber := by
    change G.annihilationNumber = t.card at hc
    have hcard := congrArg Multiset.card hu
    rw [Multiset.card_add,degreeMultiset,Multiset.card_map,card_val,card_univ] at hcard
    omega
  have ht'' := Multiset.sum_map_le_sum (s:=t) (fun x => min x d) (fun x _ => min_le_left _ _)
  have hv := capped_small u d
  have hh : (∑ v, min (G.degree v) d) =
      ((degreeMultiset G).map (fun x => min x d)).sum := by
    rw [sum_eq_multiset_sum,degreeMultiset,Multiset.map_map]
    rfl
  rw [hh,← hu,Multiset.map_add,Multiset.sum_add,← he]
  omega

omit [DecidableEq V] in
lemma of_cap (hp : p + G.kDominationNumber 2 = Fintype.card V)
    (he : G.edgeFinset.card + d*(p+s) < ∑ v, min (G.degree v) d) :
    G.annihilationNumber + s < G.kDominationNumber 2 := by
  by_contra! hn
  have hh := Nat.mul_le_mul_left d (show Fintype.card V - G.annihilationNumber ≤ p+s by omega)
  have := capped_upper G d
  omega

lemma cap_of (hG : G.Connected) (hn : 1 < Fintype.card V)
    (hp : p + G.kDominationNumber 2 = Fintype.card V)
    (hg : G.annihilationNumber + s < G.kDominationNumber 2) :
    ∃ d, 2 ≤ d ∧ d ≤ Fintype.card V ∧
      G.edgeFinset.card + d*(p+s) < ∑ v, min (G.degree v) d := by
  obtain ⟨S,hcard,hs⟩ := Gap.least_degrees G (k:=G.kDominationNumber 2-s) (by omega)
  have he : G.edgeFinset.card < ∑ v ∈ S, G.degree v := by
    by_contra! h
    have := Gap.annihilation_of_subset G h
    omega
  obtain ⟨x,hx,hmax⟩ := exists_max_image S (fun v => G.degree v) (card_pos.mp (by omega))
  let d := max 2 (G.degree x)
  have hlow (v : V) (hv : v ∉ S) : d ≤ G.degree v := by
    have ht : 2 ≤ G.degree v := by
      by_contra! h
      have hY (y : V) (hy : y ∈ S) : G.degree y = 1 := by
        have := hs y hy v hv
        have := Gap.positive hG hn y
        omega
      rw [sum_const_nat hY,mul_one] at he
      by_cases hn' : 2 < Fintype.card V
      · have hsub : S ⊆ Gap.leaves G :=
          fun y hy => mem_filter.mpr ⟨mem_univ _,hY y hy⟩
        have := (card_le_card hsub).trans (Gap.leaves_le_edges hG hn')
        omega
      have hlt := card_lt_card (show S ⊂ univ from ⟨subset_univ _,fun h => hv (h (mem_univ _))⟩)
      have hsum := sum_le_sum (s:=univ) (fun y _ => show 1 ≤ G.degree y from Gap.positive hG hn y)
      rw [sum_const,card_univ,smul_eq_mul,G.sum_degrees_eq_twice_card_edges] at hsum
      rw [card_univ] at hlt
      omega
    exact max_le ht (hs x hx v hv)
  refine ⟨d,le_max_left _ _,max_le hn (G.degree_lt_card_verts x).le,?_⟩
  have hleft : (∑ v ∈ S, min (G.degree v) d) = ∑ v ∈ S,G.degree v :=
    sum_congr rfl (fun v hv => min_eq_left ((hmax v hv).trans (le_max_right _ _)))
  have hright : (∑ v ∈ univ \ S, min (G.degree v) d) = d*(p+s) := by
    rw [sum_const_nat (m:=d) (fun v hv => min_eq_right (hlow v (mem_sdiff.mp hv).2)),
      card_sdiff_of_subset (subset_univ S),card_univ,mul_comm]
    congr 1
    omega
  rw [← sum_sdiff (subset_univ S),hleft,hright]
  omega

end CGap
