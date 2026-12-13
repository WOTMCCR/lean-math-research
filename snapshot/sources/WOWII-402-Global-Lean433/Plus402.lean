import Peaks402
import Near402

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
namespace Fine402
open Finset SimpleGraph Upper402 Cheap402 Cutoff402
variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]


theorem inside [Nonempty α] (T : Finset α) (ht : G.IsTotalDominating T) (δ : 2 ≤ G.minDegree)
    (inc : maxLayer G ⊆ T) :
    4*G.kDominationNumber 2 + G.maxDegree ≤ 2*Fintype.card α + 3*T.card +
      (I G).card + (X G).card + 2*(small G T).card := by
  have use (z : α) (hz : z ∈ maxLayer G) (S : Finset α)
      (outside : ∀ y ∉ S, G.Adj z y → y ∉ X G → y ∈ free G S) :
      G.maxDegree ≤ S.card + (X G).card + (free G S).card := by
    have sub : G.neighborFinset z ⊆ (S ∪ X G) ∪ free G S := by
      intro y hy
      by_cases e : y ∈ S
      · exact mem_union_left _ (mem_union_left _ e)
      by_cases e' : y ∈ X G
      · exact mem_union_left _ (mem_union_right _ e')
      exact mem_union_right _ (outside y e ((G.mem_neighborFinset _ _).mp hy) e')
    have bound := (card_le_card sub).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree,(mem_filter.mp hz).2] at bound
    exact bound.trans (Nat.add_le_add_right (card_union_le _ _) _)
  · obtain ⟨z,hz⟩ := G.exists_maximal_degree_vertex
    have hm : z ∈ maxLayer G := mem_filter.mpr ⟨mem_univ _,hz.symm⟩
    have h : G.maxDegree ≤ T.card + (X G).card + (free G T).card := use z hm T (by
      intro y hy hzy he
      have pos : 0 < ((maxLayer G).filter (G.Adj y)).card :=
        card_pos.mpr ⟨z,mem_filter.mpr ⟨hm,hzy.symm⟩⟩
      have ne : ((maxLayer G).filter (G.Adj y)).card ≠ 1 :=
        fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩)
      have two : 2 ≤ ((maxLayer G).filter (G.Adj y)).card := by omega
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hy⟩,
        two.trans (card_le_card (filter_subset_filter _ inc))⟩)
    have e := residual G δ T ht
    omega

theorem all_peaks (T : Finset α) (ht : G.IsTotalDominating T) (δ : 2 ≤ G.minDegree)
    (hΔ : 3 ≤ G.maxDegree) (hX : (X G).card = 0) :
    ∀ z ∈ maxLayer G,
    4*G.kDominationNumber 2 + G.maxDegree ≤ 2*Fintype.card α + 2*T.card +
      (I G).card + 2*(small G T).card + 3*(maxLayer G \ T).card + Cutoff402.count G T z := by
  let H := maxLayer G
  let E := H \ T
  let S := T ∪ E
  have c : S.card ≤ T.card+E.card := card_union_le _ _
  have sc : H ⊆ S := by
    intro z hz
    by_cases h : z ∈ T
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨hz,h⟩)
  have sub : small G S ⊆ small G T := by
    intro x hx
    obtain ⟨hxs,h2⟩ := mem_filter.mp hx
    rcases mem_union.mp hxs with e|e
    · exact mem_filter.mpr ⟨e,h2⟩
    have := (mem_filter.mp (mem_sdiff.mp e).1).2
    omega
  have total : G.IsTotalDominating S := by
    intro x
    obtain ⟨y,hy,hxy⟩ := ht x
    exact ⟨_,mem_union_left _ hy,hxy⟩
  have hsmall := card_le_card sub
  have res := residual G δ S total
  intro z hz
  have cov : G.neighborFinset z ⊆ T.filter (G.Adj z) ∪ E ∪ free G S := by
    intro y hy
    have hzy := (G.mem_neighborFinset _ _).mp hy
    by_cases hys : y ∈ S
    · rcases mem_union.mp hys with h|h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,hzy⟩))
      · exact mem_union_left _ (mem_union_right _ h)
    obtain ⟨w,hw,hwz,hyw⟩ := other G hX y z hz hzy.symm
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hys⟩,
      one_lt_card_iff.mpr ⟨w,z,mem_filter.mpr ⟨sc hw,hyw⟩,
        mem_filter.mpr ⟨sc hz,hzy.symm⟩,hwz⟩⟩)
  have co := (card_le_card cov).trans (card_union_le _ _)
  rw [card_neighborFinset_eq_degree,(mem_filter.mp hz).2] at co
  have cu := card_union_le (T.filter (G.Adj z)) E
  change 4*G.kDominationNumber 2 + G.maxDegree ≤ 2*Fintype.card α + 2*T.card +
      (I G).card + 2*(small G T).card + 3*E.card + (T.filter (G.Adj z)).card
  omega

#print axioms inside
#print axioms all_peaks

theorem upper (hc : G.Connected) (hn : 50000 ≤ Fintype.card α) (δ : 2 ≤ G.minDegree) :
    4 * G.kDominationNumber 2 + Nat.sqrt (20*Fintype.card α) + 3 ≤
      2*Fintype.card α + 4*rhs G := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases hΔ : 3 ≤ G.maxDegree
  swap
  · obtain ⟨T,ht,htc,_⟩ := total_min G hc
    have h := degree_budget G T ht
    have low := Nat.mul_le_mul_left (T.card - (small G T).card) (show G.maxDegree ≤ 2 by omega)
    have cnt : (small G T).card ≤ T.card := card_filter_le _ _
    have b := total_bound G hc
    have weak : Nat.sqrt (20*Fintype.card α) ≤ 2 * Fintype.card α := by
      have sq : 20*Fintype.card α ≤ (2*Fintype.card α)^2 := by nlinarith
      simpa only [Nat.sqrt_eq'] using Nat.sqrt_le_sqrt sq
    unfold rhs
    omega
  obtain ⟨T,ht,htc,ht2⟩ := total_min G hc
  have q := quadratic (by omega) hΔ (degree_budget G T ht)
  have cnt : (small G T).card ≤ T.card := card_filter_le _ _
  by_contra! bad
  unfold rhs at bad
  let l := (small G T).card
  let r := T.card-l
  have rt : r+l=T.card := Nat.sub_add_cancel cnt
  have q' : Nat.sqrt (20*Fintype.card α) ≤ G.maxDegree+5*r+3*l := q
  have ext (w : α) (hw : w ∈ maxLayer G) (hwt : w ∉ T) :
      G.maxDegree + 5*r + 3*l + T.card + 7*(I G).card + 8*(X G).card ≤
        Nat.sqrt (20*Fintype.card α) + Cutoff402.count G T w + 4 := by
    have e := absent G T ht δ hΔ w hw hwt
    change 4 * G.kDominationNumber 2 + G.maxDegree ≤
      2*Fintype.card α + 2*T.card + 2 + (I G).card + 2*l + Cutoff402.count G T w at e
    omega
  have sint (inc : maxLayer G ⊆ T) :
      4*G.kDominationNumber 2 + G.maxDegree + 5*r + 3*l ≤
      2*Fintype.card α + 8*T.card + (I G).card + (X G).card := by
    have e := inside G T ht δ inc
    change 4*G.kDominationNumber 2 + G.maxDegree ≤ 2*Fintype.card α + 3*T.card +
      (I G).card + (X G).card + 2*l at e
    omega
  have size : G.maxDegree+5*r+3*l+7*(I G).card+7*(X G).card ≤
      Nat.sqrt (20*Fintype.card α)+4 := by
    by_cases inc : maxLayer G ⊆ T
    · have h := sint inc
      omega
    obtain ⟨z,hz,hzt⟩ := not_subset.mp inc
    have h := ext z hz hzt
    have c : Cutoff402.count G T z ≤ T.card := card_filter_le _ _
    omega
  have hi : (I G).card = 0 := by omega
  have hx : (X G).card = 0 := by omega
  have weak : 30*Nat.sqrt (20*Fintype.card α) ≤ Fintype.card α := by
    by_contra! lt
    have hlt := Nat.mul_self_lt_mul_self_iff.mpr lt
    have hsq := Nat.sqrt_le' (20*Fintype.card α)
    nlinarith [Nat.mul_le_mul_left (Fintype.card α) hn]
  have nb : Fintype.card α ≤ T.card * G.maxDegree := by
    rw [← rt,Nat.add_mul]
    have e := Nat.mul_le_mul_left l hΔ
    have h : Fintype.card α ≤ r*G.maxDegree+2*l := degree_budget G T ht
    omega
  have ht20 : 20 ≤ T.card := by
    by_contra! lt
    have := Nat.mul_le_mul_right G.maxDegree (show T.card ≤ 19 by omega)
    omega
  have hd5 : 5 ≤ G.maxDegree := by
    by_contra! lt
    have := Nat.mul_le_mul_left T.card (show G.maxDegree ≤ 4 by omega)
    omega
  have base : 4*G.kDominationNumber 2 + G.maxDegree + 5*r ≤
      2*Fintype.card α + 8*T.card ∨
      (4*G.kDominationNumber 2 + G.maxDegree + 5*r =
       2*Fintype.card α + 8*T.card + 1 ∧ 3 ≤ (maxLayer G).card) := by
    by_cases p : 4*G.kDominationNumber 2 + G.maxDegree + 5*r ≤
        2*Fintype.card α + 8*T.card
    · exact Or.inl p
    have ni : ¬ maxLayer G ⊆ T := by
      intro inc
      have := sint inc
      omega
    obtain ⟨z,hz,hzt⟩ := not_subset.mp ni
    exact Or.inr (three_peaks G T ht δ hΔ hi hx ht20 (lt_of_not_ge p) z hz hzt)
  have few : (maxLayer G \ T).card ≤ 4 := by
    by_contra! many
    have e : Fintype.card α + 4*r ≤ r*G.maxDegree+25 := five_outside G T ht ht20
      (fun w hw hwt => by have := ext w hw hwt;omega) many
    have b : Nat.sqrt (20*Fintype.card α)+4 ≤ G.maxDegree+5*r :=
      elementary hn (by omega) (by omega)
    omega
  have p : ∀ x ∈ maxLayer G, T.card ≤ Cutoff402.count G T x + 16 := by
    intro x h
    have a := all_peaks G T ht δ hΔ hx x h
    change 4*G.kDominationNumber 2 + G.maxDegree ≤ 2*Fintype.card α + 2*T.card +
      (I G).card + 2*l + 3*(maxLayer G \ T).card + Cutoff402.count G T x at a
    omega
  rcases base with p0|⟨p1,ge3⟩
  · have ge2 := min_peaks G hc hx (fun z => by
      obtain ⟨x,_,hzx⟩ := ht z
      exact ⟨x,hzx⟩)
    obtain ⟨K,hk,ck⟩ := exists_subset_card_eq ge2
    have a : Fintype.card α + r + K.card*(T.card-18) ≤ r*G.maxDegree+2*l :=
      large_cost G T K ht ht20 hk p
    rw [ck] at a
    have b : Nat.sqrt (20*Fintype.card α)+3 ≤ G.maxDegree+5*r :=
      elementary hn (by omega) (by omega)
    omega
  · obtain ⟨K,hk,ck⟩ := exists_subset_card_eq ge3
    have a : Fintype.card α + r + K.card*(T.card-18) ≤ r*G.maxDegree+2*l :=
      large_cost G T K ht ht20 hk p
    rw [ck] at a
    have b : Nat.sqrt (20*Fintype.card α)+4 ≤ G.maxDegree+5*r :=
      elementary hn (by omega) (by omega)
    omega

theorem exact_off_boundary {n : ℕ} (hn : 50000 ≤ n)
    (avoid : (Nat.sqrt (20*n)+3)%4 ≠ 2*n%4) :
    ∃ (r k l : ℕ) (f : Fin k → Fin r) (g : Fin l → Fin r) (i : Fin k),
      Fintype.card (Booster402.W r k l) = n ∧ (Booster402.graph f g i).Connected ∧
      (Booster402.graph f g i).minDegree = 2 ∧
      ∀ {α : Type*} [Fintype α] [DecidableEq α] (J : SimpleGraph α) [DecidableRel J.Adj],
        Fintype.card α = n → J.Connected → 2 ≤ J.minDegree →
        J.kDominationNumber 2 + rhs (Booster402.graph f g i) ≤
          (Booster402.graph f g i).kDominationNumber 2 + rhs J := by
  obtain ⟨r,k,l,f,g,i,he,hc,hδ,_,_,bound⟩ := Booster402.near (n:=n) (by omega)
  refine ⟨r,k,l,f,g,i,he,hc,hδ,?_⟩
  intro α _ _ J _ hn' hj hmin
  have h := Fine402.upper J hj (by omega) hmin
  rw [hn'] at h
  omega

#print axioms Fine402.upper
#print axioms exact_off_boundary
end Fine402
