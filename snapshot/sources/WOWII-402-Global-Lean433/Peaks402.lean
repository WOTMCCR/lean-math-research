import Pressure402

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
namespace Fine402
open Finset SimpleGraph Upper402 Cheap402 Cutoff402
variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

theorem other (hX : (X G).card = 0) (x w : α) (hw : w ∈ maxLayer G) (had : G.Adj x w) :
    ∃ u ∈ maxLayer G, u ≠ w ∧ G.Adj x u := by
  by_contra! h
  have hmem : x ∈ X G := by
    refine mem_filter.mpr ⟨mem_univ _,card_eq_one.mpr ⟨w,?_⟩⟩
    ext y
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hy,hxy⟩
      by_contra n
      exact h y hy n hxy
    · rintro rfl
      exact ⟨hw,had⟩
  exact (not_lt_of_ge hX.le) (card_pos.mpr ⟨x,hmem⟩)

theorem min_peaks (hc : G.Connected) (hX : (X G).card = 0)
    (ht : ∀ z, ∃ t, G.Adj z t) : 2 ≤ (maxLayer G).card := by
  have : Nonempty α := hc.nonempty
  obtain ⟨z,hz⟩ := G.exists_maximal_degree_vertex
  have hm : z ∈ maxLayer G := mem_filter.mpr ⟨mem_univ _,hz.symm⟩
  obtain ⟨x,hzx⟩ := ht z
  obtain ⟨u,hu,huz,_⟩ := other G hX _ _ hm hzx.symm
  exact one_lt_card_iff.mpr ⟨u,z,hu,hm,huz⟩

theorem capture (T : Finset α) (ht : G.IsTotalDominating T) (δ : 2 ≤ G.minDegree)
    (hΔ : 3 ≤ G.maxDegree) (hI : (I G).card = 0)
    (ht20 : 20 ≤ T.card)
    (poor : 2*Fintype.card α + 8*T.card < 4*G.kDominationNumber 2 +
      G.maxDegree + 5*(T.card-(small G T).card))
    (z : α) (hz : z ∈ maxLayer G) (hzt : z ∉ T) :
    4 * G.kDominationNumber 2 + G.maxDegree + 5*(T.card-(small G T).card) =
      2*Fintype.card α + 8*T.card + 1 ∧
    Cutoff402.count G T z = T.card ∧
    ∀ w ∈ maxLayer G, w ≠ z → G.Adj z w := by
  have l : (small G T).card ≤ T.card := card_filter_le _ _
  have ext (w : α) (hw : w ∈ maxLayer G) (hwt : w ∉ T) :
      T.card ≤ Cutoff402.count G T w + 1 ∧ (small G T).card = 0 := by
    have b := absent G T ht δ hΔ w hw hwt
    have c : Cutoff402.count G T w ≤ T.card := card_filter_le _ _
    omega
  obtain ⟨p,bz⟩ := ext z hz hzt
  have p' : Cutoff402.count G T z ≤ T.card := card_filter_le _ _
  let S := insert z T
  have sub : small G S ⊆ small G T := by
    intro x hx
    obtain ⟨hxs,h2⟩ := mem_filter.mp hx
    rcases mem_insert.mp hxs with e|e
    · subst x
      have := (mem_filter.mp hz).2
      omega
    · exact mem_filter.mpr ⟨e,h2⟩
  have hsub : G.neighborFinset z ⊆ T.filter (G.Adj z) ∪ free G S := by
    intro y hy
    have hzy := (G.mem_neighborFinset _ _).mp hy
    by_cases e : y ∈ T
    · exact mem_union_left _ (mem_filter.mpr ⟨e,hzy⟩)
    have ny : y ∉ S := fun h => (mem_insert.mp h).elim (fun he => hzy.ne he.symm) e
    obtain ⟨u,hu,hyu⟩ := ht y
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ny⟩,
      one_lt_card_iff.mpr ⟨z,u,mem_filter.mpr ⟨mem_insert_self _ _,hzy.symm⟩,
        mem_filter.mpr ⟨mem_insert_of_mem hu,hyu⟩,fun h => hzt (h.symm ▸ hu)⟩⟩)
  have cardS : S.card = T.card+1 := card_insert_of_notMem hzt
  have b := card_le_card sub
  have e := strict_residual G δ ht z hzt (by omega) hI (by change (small G S).card=0;omega)
  change 4 * G.kDominationNumber 2 + (free G S).card < 2*Fintype.card α + 2*S.card at e
  have cardZ : (G.neighborFinset z).card = G.maxDegree :=
    (G.card_neighborFinset_eq_degree z).trans (mem_filter.mp hz).2
  have hu := card_union_le (T.filter (G.Adj z)) (free G S)
  change (T.filter (G.Adj z) ∪ free G S).card ≤ Cutoff402.count G T z + (free G S).card at hu
  have hl := card_le_card hsub
  refine ⟨by omega,by omega,?_⟩
  have he : T.filter (G.Adj z) = T :=
    eq_of_subset_of_card_le (filter_subset _ _) (by change T.card ≤ Cutoff402.count G T z;omega)
  have cover : T.filter (G.Adj z) ∪ free G S ⊆ G.neighborFinset z :=
    (eq_of_subset_of_card_le hsub (by omega)).symm.subset
  intro w hw hn
  apply (G.mem_neighborFinset z w).mp
  apply cover
  by_cases hwt : w ∈ T
  · exact mem_union_left _ (by rw [he];exact hwt)
  have nw : w ∉ S := fun h => (mem_insert.mp h).elim hn hwt
  have h := (ext w hw hwt).1
  have c : 2 ≤ Cutoff402.count G T w := by omega
  exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,nw⟩,
    c.trans (card_le_card (filter_subset_filter _ (subset_insert _ _)))⟩)

theorem three_peaks (T : Finset α) (ht : G.IsTotalDominating T) (δ : 2 ≤ G.minDegree)
    (hΔ : 3 ≤ G.maxDegree) (hI : (I G).card = 0) (hX : (X G).card = 0)
    (ht20 : 20 ≤ T.card)
    (poor : 2*Fintype.card α + 8*T.card < 4*G.kDominationNumber 2 +
      G.maxDegree + 5*(T.card-(small G T).card))
    (z : α) (hz : z ∈ maxLayer G) (hzt : z ∉ T) :
    4 * G.kDominationNumber 2 + G.maxDegree + 5*(T.card-(small G T).card) =
      2*Fintype.card α + 8*T.card + 1 ∧ 3 ≤ (maxLayer G).card := by
  obtain ⟨a,_,h⟩ := capture G T ht δ hΔ hI ht20 poor z hz hzt
  obtain ⟨x,_,hZX⟩ := ht z
  obtain ⟨u,hu,huz,_⟩ := other G hX _ _ hz hZX.symm
  obtain ⟨v,hv,hvu,hzv⟩ := other G hX _ _ hu (h u hu huz)
  have bound : 2 ≤ ((maxLayer G).erase z).card := one_lt_card_iff.mpr
    ⟨v,u,mem_erase.mpr ⟨hzv.ne.symm,hv⟩,mem_erase.mpr ⟨huz,hu⟩,hvu⟩
  rw [card_erase_of_mem hz] at bound
  exact ⟨a,by omega⟩

#print axioms other
#print axioms min_peaks
#print axioms capture
#print axioms three_peaks
end Fine402
