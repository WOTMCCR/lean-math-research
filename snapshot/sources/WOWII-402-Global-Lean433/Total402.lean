import Spare402

/-! Global upper envelope. The leaf branch works from order 13.
The leafless branch here uses the general square-root bound. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2100000

namespace Global402
open Finset SimpleGraph Upper402 Stop402
variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

variable (G)

omit [DecidableEq α] in
theorem isolated_edge {l v : α} (hl : G.degree l = 1) (hv : G.degree v = 1)
    (e : G.Adj l v) (hn : 2 < Fintype.card α)
    {T : Finset α} (ht : G.IsTotalDominating T) : 4 ≤ T.card := by
  classical
  have lv {x : α} (h : G.Adj l x) : x = v := (degree_eq_one_iff_existsUnique_adj.mp hl).unique h e
  have vl {x : α} (h : G.Adj v x) : x = l := (degree_eq_one_iff_existsUnique_adj.mp hv).unique h e.symm
  obtain ⟨a,ha,ax⟩ := ht l
  obtain ⟨b,hb,bx⟩ := ht v
  have vt : v ∈ T := lv ax ▸ ha
  have lt : l ∈ T := vl bx ▸ hb
  let K : Finset α := {l,v}
  have k : K.card = 2 := by simp [K,e.ne]
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (univ \ K).card by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,k];omega)
  have next {x y : α} (h : x ∉ K) (adj : G.Adj x y) : y ∉ K := by
    simp only [K,mem_insert,mem_singleton] at h ⊢
    rintro (rfl|rfl)
    · exact h (.inr (lv adj.symm))
    exact h (.inl (vl adj.symm))
  obtain ⟨y,hy,hwy⟩ := ht w
  obtain ⟨z,hz,hyz⟩ := ht y
  have yn := next (mem_sdiff.mp hw).2 hwy
  have zn := next yn hyz
  have kt : K ⊆ T := insert_subset lt (singleton_subset_iff.mpr vt)
  have c := one_lt_card_iff.mpr (show ∃ y z, y ∈ T \ K ∧ z ∈ T \ K ∧ y ≠ z from
    ⟨y,z,mem_sdiff.mpr ⟨hy,yn⟩,mem_sdiff.mpr ⟨hz,zn⟩,hyz.ne⟩)
  rw [card_sdiff_of_subset kt,k] at c
  omega

theorem pendant {l v : α} (e : G.Adj l v) (hl : G.degree l = 1)
    (hn : 13 ≤ Fintype.card α) (hX : (X G).card = 0)
    {T : Finset α} (ht : G.IsTotalDominating T) (ts : T.card = 2) :
    2*G.kDominationNumber 2 ≤ Fintype.card α := by
  have leaf (x : α) : G.Adj l x ↔ x = v :=
    ⟨fun h => (degree_eq_one_iff_existsUnique_adj.mp hl).unique h e,fun h => h ▸ e⟩
  have md : G.degree v < G.maxDegree := by
    refine lt_of_le_of_ne (G.degree_le_maxDegree _) ?_
    intro top
    obtain ⟨_,_,ne,h⟩ := other_high G hX (mem_filter.mpr ⟨mem_univ _,top⟩) e
    exact ne ((leaf _).mp h)
  obtain ⟨a,ha,ea⟩ := ht l
  have vt : v ∈ T := (leaf _).mp ea ▸ ha
  obtain ⟨u,hu⟩ := card_eq_one.mp (show (T.erase v).card = 1 by
    rw [card_erase_of_mem vt,ts])
  have cover (x : α) : G.Adj x u ∨ G.Adj x v := by
    obtain ⟨y,hy,hxy⟩ := ht x
    by_cases yv : y = v
    · exact .inr (yv ▸ hxy)
    have hy' := mem_erase.mpr ⟨yv,show y ∈ T from hy⟩
    rw [hu,mem_singleton] at hy'
    exact .inl (hy' ▸ hxy)
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  have eq : A ∪ B = univ := by
    ext x
    simp only [A,B,mem_union,mem_neighborFinset,mem_univ,iff_true]
    exact (cover x).imp Adj.symm Adj.symm
  have c := card_union_add_card_inter A B
  rw [eq,card_univ] at c
  have da : A.card = G.degree u := card_neighborFinset_eq_degree _ _
  have db : B.card = G.degree v := card_neighborFinset_eq_degree _ _
  have mu := G.degree_le_maxDegree u
  have : Nonempty α := ⟨l⟩
  by_cases slack : Fintype.card α + 2 ≤ 2*G.maxDegree
  · have := Stop402.universal G hX
    omega
  have disj : Disjoint A B := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega))
  have cross (x : α) : G.Adj x u ↔ ¬ G.Adj x v := by
    refine ⟨fun h k => Finset.disjoint_left.mp disj
      ((G.mem_neighborFinset _ _).mpr h.symm) ((G.mem_neighborFinset _ _).mpr k.symm),
      fun h => (cover x).resolve_right h⟩
  let C : Axis G := ⟨u,v,l,by omega,by omega,by omega,by omega,cross,leaf,hX⟩
  have := C.critical
  omega

theorem leaves (hc : G.Connected) (hn : 13 ≤ Fintype.card α) (hδ : G.minDegree = 1) :
    2*G.kDominationNumber 2 + 12 ≤ Fintype.card α + 2*rhs G := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨T,ht,ts,lo⟩ := total_min G hc
  have b := total_bound G hc
  unfold rhs
  by_cases high : 4 ≤ T.card
  · omega
  obtain ⟨l,hl⟩ := G.exists_minimal_degree_vertex
  have dl := hl.symm.trans hδ
  have li : l ∈ I G := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hl.symm⟩,?_⟩
    intro v hv e
    have dv := (mem_filter.mp hv).2.trans hδ
    exact high (isolated_edge G dl dv e (by omega) ht)
  have pos := card_pos.mpr (show (I G).Nonempty from ⟨l,li⟩)
  by_cases eq : T.card = 2 ∧ (X G).card = 0
  · obtain ⟨v,e,_⟩ := degree_eq_one_iff_existsUnique_adj.mp dl
    have := pendant G e dl hn eq.2 ht eq.1
    omega
  omega

theorem upper (hc : G.Connected) (hn : 29 ≤ Fintype.card α) :
    2*G.kDominationNumber 2 + 12 ≤ Fintype.card α + 2*rhs G := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have := hc.preconnected.minDegree_pos_of_nontrivial
  by_cases one : G.minDegree = 1
  · exact leaves G hc (by omega) one
  have := Cheap402.sharp_no_leaves G hc (by omega) (by omega)
  have low : 24 ≤ Nat.sqrt (20*Fintype.card α) := Nat.le_sqrt'.mpr (by omega)
  omega

#print axioms isolated_edge
#print axioms pendant
#print axioms leaves
#print axioms upper
end Global402
