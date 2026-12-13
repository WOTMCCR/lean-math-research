import TwoSided402

/-! A strict square-root cutoff: simultaneous equality cannot hold at both
the residual covering bound and the total-degree budget. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
namespace Cutoff402
open Finset SimpleGraph Upper402 Cheap402
variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

def count (T : Finset α) (x : α) := (T.filter (G.Adj x)).card
def surplus (T : Finset α) (x : α) := count G T x - 1

theorem resources (T : Finset α) (ht : G.IsTotalDominating T) :
    Fintype.card α + ∑ x, surplus G T x ≤
      (T.card - (small G T).card) * G.maxDegree + 2 * (small G T).card := by
  have row (x : α) : 1 + surplus G T x = ∑ t ∈ T, if G.Adj x t then 1 else 0 := by
    obtain ⟨t,htu,hxt⟩ := ht x
    have pos : 0 < (T.filter (G.Adj x)).card := card_pos.mpr ⟨t,mem_filter.mpr ⟨htu,hxt⟩⟩
    rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_one,surplus,count]
    rw [Nat.add_comm,Nat.sub_add_cancel pos]
  have col (t : α) : ∑ x, (if G.Adj x t then (1:ℕ) else 0) = G.degree t := by
    have f : univ.filter (fun x => G.Adj x t) = G.neighborFinset t := by
      ext x
      simp [adj_comm]
    rw [← sum_filter,sum_const,smul_eq_mul,Nat.mul_one,f,card_neighborFinset_eq_degree]
  have e : Fintype.card α + ∑ x, surplus G T x = ∑ t ∈ T, G.degree t := by
    have h := sum_congr (s₁:=univ) rfl (fun x _ => row x)
    rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,Nat.mul_one,sum_comm] at h
    exact h.trans (sum_congr rfl (fun t _ => col t))
  rw [e]
  let L := small G T
  let H := T \ L
  have sub : L ⊆ T := filter_subset _ _
  have hg : ∑ t ∈ H, G.degree t ≤ ∑ _ ∈ H, G.maxDegree :=
    sum_le_sum (fun t _ => G.degree_le_maxDegree t)
  have hl : ∑ t ∈ L, G.degree t = ∑ _ ∈ L, (2:ℕ) :=
    sum_congr rfl (fun _ h => (mem_filter.mp h).2)
  have hs : H.card = T.card - L.card := card_sdiff_of_subset sub
  rw [sum_const,smul_eq_mul,hs] at hg
  rw [sum_const,smul_eq_mul,Nat.mul_comm] at hl
  rw [← sum_sdiff sub, hl]
  exact Nat.add_le_add_right hg _

theorem absent (T : Finset α) (ht : G.IsTotalDominating T) (δ : 2 ≤ G.minDegree)
    (hΔ : 3 ≤ G.maxDegree) (z : α) (hz : z ∈ maxLayer G) (hzt : z ∉ T) :
    4 * G.kDominationNumber 2 + G.maxDegree ≤
      2*Fintype.card α + 2*T.card + 2 + (I G).card + 2*(small G T).card + count G T z := by
  let S := insert z T
  have sub : small G S ⊆ small G T := by
    intro x hx
    obtain ⟨hxs,h2⟩ := mem_filter.mp hx
    rcases mem_insert.mp hxs with e|e
    · subst x
      have := (mem_filter.mp hz).2
      omega
    · exact mem_filter.mpr ⟨e,h2⟩
  have total : G.IsTotalDominating S := by
    intro x
    obtain ⟨y,hy,hxy⟩ := ht x
    exact ⟨_,mem_insert_of_mem hy,hxy⟩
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
  have e := residual G δ S total
  have cardZ : (G.neighborFinset z).card = G.maxDegree :=
    (G.card_neighborFinset_eq_degree z).trans (mem_filter.mp hz).2
  have hu := (card_le_card hsub).trans (card_union_le _ _)
  unfold count
  omega

omit [DecidableEq α] in
theorem duplicate_bound (T : Finset α) (z : α) :
    surplus G T z ≤ ∑ x, surplus G T x :=
  single_le_sum (f:=surplus G T) (fun _ _ => Nat.zero_le _) (mem_univ z)

theorem full_extra (T : Finset α) (ht : G.IsTotalDominating T)
    (ht5 : 5 ≤ T.card) (hΔ : 5 ≤ G.maxDegree) (hX : (X G).card = 0)
    (z : α) (hz : z ∈ maxLayer G) (hzt : z ∉ T)
    (full : ∀ w ∈ maxLayer G, w ∉ T → count G T w = T.card) :
    T.card + 1 ≤ ∑ x, surplus G T x := by
  let C := univ.erase z
  have first : surplus G T z + 1 = T.card := by
    rw [surplus,full z hz hzt]
    omega
  have split : ∑ x ∈ C, surplus G T x + surplus G T z = ∑ x, surplus G T x :=
    sum_erase_add _ _ (mem_univ z)
  by_contra! bad
  have small_rest : ∑ x ∈ C, surplus G T x < 2 := by omega
  have inside (w : α) (hw : w ∈ maxLayer G) (hne : w ≠ z) : w ∈ T := by
    by_contra e
    have cnt := full _ hw e
    have ss := single_le_sum (f:=surplus G T) (s:=C) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hne,mem_univ _⟩)
    have sur : surplus G T w = T.card - 1 := by rw [surplus,cnt]
    omega
  have other (x w : α) (hw : w ∈ maxLayer G) (had : G.Adj x w) :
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
  have all : ∀ t ∈ T, G.Adj z t := by
    have he : T.filter (G.Adj z) = T :=
      eq_of_subset_of_card_le (filter_subset _ _) (full z hz hzt).ge
    exact fun t h => (mem_filter.mp (show t ∈ T.filter (G.Adj z) by rw [he];exact h)).2
  obtain ⟨t,htt,hzt'⟩ := ht z
  obtain ⟨u,hu,huz,_⟩ := other t z hz hzt'.symm
  have ut := inside u hu huz
  obtain ⟨v,hv,hvu,hzv⟩ := other z u hu (all u ut)
  have vt := inside v hv hzv.ne.symm
  let B := C.filter (fun x => 1 ≤ surplus G T x)
  have bc : B.card ≤ 1 := by
    have h : ∑ _ ∈ B, (1:ℕ) ≤ ∑ x ∈ C, surplus G T x :=
      (sum_le_sum (s:=B) (fun _ hx => (mem_filter.mp hx).2)).trans
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
    rw [sum_const,smul_eq_mul,Nat.mul_one] at h
    omega
  have shared (x : α) (a b : α) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b)
      (hxa : G.Adj x a) (hxb : G.Adj x b) : x ∈ insert z B := by
    by_cases e : x = z
    · exact mem_insert.mpr (Or.inl e)
    have h : 1 < count G T x := one_lt_card_iff.mpr
      ⟨a,b,mem_filter.mpr ⟨ha,hxa⟩,mem_filter.mpr ⟨hb,hxb⟩,hab⟩
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨e,mem_univ _⟩,
      by unfold surplus;omega⟩)
  have cover (w : α) (hw : w ∈ maxLayer G) (wt : w ∈ T) :
      G.neighborFinset w ⊆ G.neighborFinset z ∪ insert z B := by
    intro x hx
    by_cases e : G.Adj x z
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr e.symm)
    have hxw := ((G.mem_neighborFinset _ _).mp hx).symm
    obtain ⟨a,ha,haw,hxa⟩ := other x w hw hxw
    have at' := inside a ha (fun q => e (q ▸ hxa))
    exact mem_union_right _ (shared x a w at' wt haw hxa hxw)
  have common : G.neighborFinset u ∩ G.neighborFinset v ⊆ insert z B := by
    intro x hx
    obtain ⟨hxu,hxv⟩ := mem_inter.mp hx
    exact shared x v u vt ut hvu ((G.mem_neighborFinset _ _).mp hxv).symm
      ((G.mem_neighborFinset _ _).mp hxu).symm
  have hu' := (card_le_card (union_subset (cover u hu ut) (cover v hv vt))).trans
    (card_union_le _ _)
  have hi' := card_le_card common
  have h := card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  have hc := card_insert_le z B
  rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,(mem_filter.mp hu).2,
    (mem_filter.mp hv).2] at h
  rw [card_neighborFinset_eq_degree,(mem_filter.mp hz).2] at hu'
  omega

theorem upper (hc : G.Connected) (hn : 500 ≤ Fintype.card α) (δ : 2 ≤ G.minDegree) :
    4 * G.kDominationNumber 2 + Nat.sqrt (20*Fintype.card α) ≤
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
  by_cases inc : maxLayer G ⊆ T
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
    unfold rhs
    omega
  obtain ⟨z,hz,hzt⟩ := not_subset.mp inc
  by_contra! bad
  unfold rhs at bad
  let l := (small G T).card
  let r := T.card-l
  have rt : r+l=T.card := Nat.sub_add_cancel cnt
  have total : Fintype.card α + ∑ x, surplus G T x ≤ r*G.maxDegree+2*l := resources G T ht
  have weak : 5*Nat.sqrt (20*Fintype.card α) ≤ Fintype.card α := by
    by_contra! lt
    have hlt := Nat.mul_self_lt_mul_self_iff.mpr lt
    have hsq := Nat.sqrt_le' (20*Fintype.card α)
    nlinarith [Nat.mul_le_mul_left (Fintype.card α) hn]
  have q' : Nat.sqrt (20*Fintype.card α) ≤ G.maxDegree+5*r+3*l := q
  have bd (w : α) (hw : w ∈ maxLayer G) (hwt : w ∉ T) :
      G.maxDegree + 5*r + 3*l + T.card + 8*(X G).card ≤
        Nat.sqrt (20*Fintype.card α) + count G T w + 1 := by
    have e := absent G T ht δ hΔ w hw hwt
    change 4 * G.kDominationNumber 2 + G.maxDegree ≤
      2*Fintype.card α + 2*T.card + 2 + (I G).card + 2*l + count G T w at e
    omega
  have hcz : count G T z ≤ T.card := card_filter_le _ _
  have bz := bd z hz hzt
  have hx : (X G).card = 0 := by omega
  have size : G.maxDegree+5*r+3*l ≤ Nat.sqrt (20*Fintype.card α)+1 := by omega
  have nb : Fintype.card α ≤ T.card * G.maxDegree := by
    rw [← rt,Nat.add_mul]
    have e := Nat.mul_le_mul_left l hΔ
    omega
  have ht5 : 5 ≤ T.card := by
    by_contra! lt
    have := Nat.mul_le_mul_right G.maxDegree (show T.card ≤ 4 by omega)
    omega
  have hd5 : 5 ≤ G.maxDegree := by
    by_contra! lt
    have := Nat.mul_le_mul_left T.card (show G.maxDegree ≤ 4 by omega)
    omega
  have full : ∀ w ∈ maxLayer G, w ∉ T → count G T w = T.card := by
    intro w hw hwt
    have h := bd w hw hwt
    have pos : 1 ≤ surplus G T w := by unfold surplus;omega
    have dc := duplicate_bound G T w
    have s : Fintype.card α < r*G.maxDegree+2*l := by omega
    have qs := quadratic_strict (by omega) hΔ s
    have cc : count G T w ≤ T.card := card_filter_le _ _
    omega
  have he := full_extra G T ht ht5 hd5 hx z hz hzt full
  have hbound : Fintype.card α < r*(G.maxDegree-1)+2*l := by
    have e : r*(G.maxDegree-1)+r=r*G.maxDegree := by
      rw [←Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
    omega
  have qr := quadratic_strict (by omega) (by omega) hbound
  omega

#print axioms resources
#print axioms absent
#print axioms full_extra
#print axioms upper
end Cutoff402
