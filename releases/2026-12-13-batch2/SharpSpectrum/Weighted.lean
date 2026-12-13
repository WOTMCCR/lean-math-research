module
public import Supports

@[expose] public section

namespace Total
open Finset SimpleGraph Mixed

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma allocate (S L T Y X I : Finset V) (c : V → ℕ) (hs : L.card = S.card)
    (hy : Y.card ≤ T.card)
    (h : ∀ v,
      5 * (if v ∈ L then 1 else 0) + (if v ∈ S then 1 else 0) +
      3 * (if v ∈ T then 1 else 0) + 3 * (if v ∈ Y then 1 else 0) +
      2 * (if v ∈ X then 1 else 0) + (if v ∈ I then c v else 0) ≤ weight G v) :
    6*S.card + 6*Y.card + 2*X.card + ∑ v ∈ I, c v ≤ ∑ v, weight G v := by
  have hh := sum_le_sum (s:=univ) (fun v _ => h v)
  simp only [sum_add_distrib,← mul_sum,← sum_filter,sum_const,filter_mem_eq_inter,univ_inter,
    smul_eq_mul,mul_one] at hh
  omega

theorem weighted_total (hG : G.Connected) (hn : 2 < Fintype.card V) :
    6*G.totalDominationNumber ≤ ∑ v, weight G v := by
  classical
  obtain ⟨S,L,R,p⟩ := supports_exist hG hn
  obtain ⟨T,Y,ht,hyR,hyT,hT,hY⟩ := forced_exist p
  let X := R \ Y
  let I := univ.filter (fun v => Miss G S v ∧ Miss G Y v)
  let N := fun v => G.neighborFinset v ∩ R
  have hi (v : V) : v ∈ I ↔ Miss G S v ∧ Miss G Y v := by simp [I]
  have ti (v : V) (hv : v ∈ T) : v ∉ I := by
    obtain ⟨w,hw,ha⟩ := hT v hv
    exact fun h => ((hi v).mp h).2 w hw ha
  have yi (v : V) (hv : v ∈ Y) : v ∉ I := by
    obtain ⟨w,hw,ha⟩ := hY v hv
    exact fun h => ((hi v).mp h).1 w hw ha
  have nv (v : V) (hv : v ∈ I) : N v ⊆ X ∧ 2 ≤ (N v).card := by
    obtain ⟨hms,hmy⟩ := (hi v).mp hv
    refine ⟨?_,?_⟩
    · intro w hw
      obtain ⟨ha,hr⟩ := mem_inter.mp hw
      exact mem_sdiff.mpr ⟨hr,fun hw => hmy w hw ((G.mem_neighborFinset v w).mp ha)⟩
    · have h₁ := miss_leaf_free hG hn p hms
      unfold N
      by_cases hs : v ∈ S
      · have h₂ : G.degree v ≠ 2 := fun h => ti v ((ht v).mpr ⟨hs,h,hms⟩) hv
        have := miss_support_neighbors p hs hms
        omega
      · rw [miss_ordinary_neighbors p hs hms]
        exact h₁
  obtain ⟨D,hd,hD⟩ := indexed_cover X I N nv
  have hbound : G.totalDominationNumber ≤ S.card + Y.card + D.card := by
    apply le_trans (b:=(S ∪ Y ∪ D).card)
    · apply domination_le
      intro v
      by_cases hv : v ∈ I
      · obtain ⟨w,hw,ha⟩ := hd v hv
        exact ⟨w,mem_union_right _ hw,(G.mem_neighborFinset v w).mp (mem_inter.mp ha).1⟩
      by_contra! hh
      apply hv
      apply (hi v).mpr
      exact ⟨fun w hw => hh w (mem_union_left _ (mem_union_left _ hw)),
        fun w hw => hh w (mem_union_left _ (mem_union_right _ hw))⟩
    · exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hw : 6*S.card + 6*Y.card + 2*X.card + ∑ v ∈ I, charge (N v) ≤ ∑ v, weight G v := by
    apply allocate S L T Y X I (fun v => charge (N v)) p.eqcard hyT
    intro v
    have h₀ := weight_ge G v
    have hc : charge (N v) ≤ 2 := by unfold charge;split <;> omega
    by_cases hs : v ∈ S
    · have hl : v ∉ L := by
        intro hl
        have := p.big v hs
        have := p.leaf v hl
        omega
      have hr : v ∉ R := fun hr => ((p.rest v).mp hr).1 hs
      have hy : v ∉ Y := fun hy => hr (hyR hy)
      have hx : v ∉ X := fun hx => hr (mem_sdiff.mp hx).1
      by_cases ht' : v ∈ T
      · have h₂ := ((ht v).mp ht').2.1
        simp [hs,hl,hx,hy,ht',ti v ht',weight,h₂]
      · simp only [ite_eq_right hl,ite_eq_left hs,ite_eq_right hx,ite_eq_right hy,ite_eq_right ht']
        split <;> omega
    have ht' : v ∉ T := fun h => hs (((ht v).mp h).1)
    by_cases hl : v ∈ L
    · have hr : v ∉ R := fun hr => ((p.rest v).mp hr).2 hl
      have hy : v ∉ Y := fun hy => hr (hyR hy)
      have hx : v ∉ X := fun hx => hr (mem_sdiff.mp hx).1
      have hi' : v ∉ I := by
        intro hv
        have := miss_leaf_free hG hn p ((hi v).mp hv).1
        have := p.leaf v hl
        omega
      simp [hs,hl,hx,hy,ht',hi',weight,p.leaf v hl]
    have hr := (p.rest v).mpr ⟨hs,hl⟩
    by_cases hy : v ∈ Y
    · have hx : v ∉ X := fun hx => (mem_sdiff.mp hx).2 hy
      simpa [hs,hl,hx,hy,ht',yi v hy] using h₀
    have hx : v ∈ X := mem_sdiff.mpr ⟨hr,hy⟩
    by_cases hv : v ∈ I
    · have he : (N v).card = G.degree v := miss_ordinary_neighbors p hs ((hi v).mp hv).1
      simp only [ite_eq_right hl,ite_eq_right hs,ite_eq_left hx,ite_eq_right hy,ite_eq_right ht',ite_eq_left hv,
        weight,charge,he]
      split_ifs <;> omega
    · simp only [ite_eq_right hl,ite_eq_right hs,ite_eq_left hx,ite_eq_right hy,ite_eq_right ht',ite_eq_right hv]
      omega
  omega

theorem weighted_total_counts (hG : G.Connected) (hn : 2 < Fintype.card V) :
    6*G.totalDominationNumber ≤ 3*Fintype.card V + 2*(leaves G).card +
      (univ.filter fun v => G.degree v = 2).card := by
  rw [← weight_total]
  exact weighted_total hG hn

end Total
