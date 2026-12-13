import Cutoff402

/-! Strict residual budget when a new high vertex is adjoined to a total
dominating set. The greedy proof remembers spent and untouched free vertices. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
namespace Fine402
open Finset SimpleGraph Upper402 Cheap402 Cutoff402

variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

theorem strict_greedy (B C : Finset α)
    (htwo : ∀ x ∈ C, 2 ≤ (B.filter (G.Adj x)).card) :
    (∃ D ⊆ B ∪ C, Covers G C D ∧ 4 * D.card < 2*C.card+B.card) ∨
    (2*C.card = B.card ∧ ∀ b ∈ B, ∃ c ∈ C, G.Adj b c) := by
  have use (b : α) (hb : b ∈ B) (U : Finset α) (hs : U ⊆ C)
      (out : ∀ x ∈ U, ¬ G.Adj b x) :
      ∃ D ⊆ B ∪ C, Covers G U D ∧ 4 * D.card < 2*U.card+B.card := by
    have same (x : α) (hx : x ∈ U) : 2 ≤ ((B.erase b).filter (G.Adj x)).card := by
      apply (htwo x (hs hx)).trans
      apply card_le_card
      intro y hy
      obtain ⟨hy,hxy⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨by rintro rfl;exact out x hx hxy.symm,hy⟩,hxy⟩
    obtain ⟨D,hd,hcov,h⟩ := greedy G (B.erase b) U ∅
      (fun x hx => (show 1 ≤ 2 by decide).trans (same x hx)) (fun x hx _ => same x hx)
    rw [card_empty,add_zero] at h
    have hlt := card_erase_lt_of_mem hb
    have sub := union_subset_union (erase_subset b B) hs
    exact ⟨D,hd.trans sub,hcov,by omega⟩
  by_cases choice : ∃ b ∈ B, 2 ≤ (C.filter (G.Adj b)).card
  · obtain ⟨b,hb,h2⟩ := choice
    let U := C.filter (G.Adj b)
    have hs : U ⊆ C := filter_subset _ _
    have hsub : C \ U ⊆ C := sdiff_subset
    have hcard := card_sdiff_add_card_eq_card hs
    change 2 ≤ U.card at h2
    obtain ⟨D,hd,hcov,hbnd⟩ := use b hb _ hsub (fun x hx h => (mem_sdiff.mp hx).2
      (mem_filter.mpr ⟨hsub hx,h⟩))
    refine .inl ⟨insert b D,insert_subset (mem_union_left _ hb) hd,?_,?_⟩
    · intro x hx hn
      by_cases hxu : x ∈ U
      · exact ⟨b,mem_insert_self _ _,(mem_filter.mp hxu).2.symm⟩
      obtain ⟨y,hy,hxy⟩ := hcov x (mem_sdiff.mpr ⟨hx,hxu⟩) (fun e => hn (mem_insert_of_mem e))
      exact ⟨y,mem_insert_of_mem hy,hxy⟩
    · have := card_insert_le b D
      omega
  push Not at choice
  let N := fun x => B.filter (G.Adj x)
  have hd : (C : Set α).PairwiseDisjoint N := by
    intro x hx y hy hxy
    refine disjoint_left.mpr ?_
    intro b hbx hby
    obtain ⟨hb,hxb⟩ := mem_filter.mp hbx
    have h2 : 1 < (C.filter (G.Adj b)).card := one_lt_card_iff.mpr
      ⟨x,y,mem_filter.mpr ⟨hx,hxb.symm⟩,mem_filter.mpr ⟨hy,(mem_filter.mp hby).2.symm⟩,hxy⟩
    exact (not_lt_of_ge h2) (choice b hb)
  have hs : C.biUnion N ⊆ B := by
    intro b hb
    obtain ⟨_,_,hn⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp hn).1
  have total := card_le_card hs
  rw [card_biUnion hd] at total
  have lower : ∑ _ ∈ C, (2:ℕ) ≤ ∑ x ∈ C, (N x).card := sum_le_sum htwo
  rw [sum_const,smul_eq_mul] at lower
  by_cases bound : 2*C.card < B.card
  · exact .inl ⟨C,subset_union_right,fun _ h hn => False.elim (hn h),by omega⟩
  by_cases cover : ∀ b ∈ B, ∃ c ∈ C, G.Adj b c
  · exact .inr ⟨by omega,cover⟩
  push Not at cover
  obtain ⟨b,hb,h⟩ := cover
  exact .inl (use b hb C Subset.rfl h)

variable [Fintype α]

theorem strict_residual (δ : 2 ≤ G.minDegree) {T : Finset α} (ht : G.IsTotalDominating T)
    (z : α) (hz : z ∉ T) (hp : 2 ≤ Cutoff402.count G T z) (hI : (I G).card = 0)
    (hL : (small G (insert z T)).card = 0) :
    4 * G.kDominationNumber 2 + (free G (insert z T)).card <
      2 * Fintype.card α + 2 * (insert z T).card := by
  let S := insert z T
  have hs : G.IsTotalDominating S := by
    intro x
    obtain ⟨y,hy,hxy⟩ := ht x
    exact ⟨y,mem_insert_of_mem hy,hxy⟩
  let B := free G S
  let A := need G S
  let C := isolated G S
  let J := A \ C
  have ca : C ⊆ A := filter_subset _ _
  have ja : J ⊆ A := sdiff_subset
  have jgood : ∀ x ∈ J, ∃ y ∈ J, G.Adj x y := by
    intro x hx
    have xa := ja hx
    have hn : x ∉ C := (mem_sdiff.mp hx).2
    have h : ∃ y ∈ A, G.Adj x y := by
      by_contra! bad
      exact hn (mem_filter.mpr ⟨xa,bad⟩)
    obtain ⟨y,hy,hxy⟩ := h
    exact ⟨y,mem_sdiff.mpr ⟨hy,fun e => (mem_filter.mp e).2 x xa hxy.symm⟩,hxy⟩
  obtain ⟨R,hr,cr,br⟩ := half G J jgood
  have ex : excepts G S = ∅ := by
    have e := except_count G S
    change (small G S).card = 0 at hL
    exact card_eq_zero.mp (by omega)
  have htwo : ∀ x ∈ C, 2 ≤ (B.filter (G.Adj x)).card :=
    fun x hx => isolated_two G δ S x hx (by rw [ex];simp)
  have b₃ : J.card + C.card = A.card := card_sdiff_add_card_eq_card ca
  have b₄ : A.card + B.card = (univ \ S).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have b₅ := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at b₅
  change 4 * G.kDominationNumber 2 + B.card < 2 * Fintype.card α + 2 * S.card
  rcases strict_greedy G B C htwo with ⟨U,hu,cu,bu⟩|⟨eq,covered⟩
  · let D := S ∪ (R ∪ U)
    have out : R ∪ U ⊆ univ \ S := by
      have a : A ⊆ univ \ S := sdiff_subset
      have b : B ⊆ univ \ S := filter_subset _ _
      exact union_subset (hr.trans (ja.trans a)) (hu.trans (union_subset b (ca.trans a)))
    have good : G.IsKDominating 2 D := by
      intro x hx
      have xn : x ∉ S := fun e => hx (mem_union_left _ e)
      by_cases xb : x ∈ B
      · exact (mem_filter.mp xb).2.trans (card_le_card (filter_subset_filter _ subset_union_left))
      have xa : x ∈ A := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,xn⟩,xb⟩
      have ex : ∃ y ∈ R ∪ U, G.Adj x y := by
        by_cases xc : x ∈ C
        · obtain ⟨y,hy,hxy⟩ := cu x xc (fun e => hx (mem_union_right _ (mem_union_right _ e)))
          exact ⟨_,mem_union_right _ hy,hxy⟩
        · obtain ⟨y,hy,hxy⟩ := cr x (mem_sdiff.mpr ⟨xa,xc⟩)
            (fun e => hx (mem_union_right _ (mem_union_left _ e)))
          exact ⟨_,mem_union_left _ hy,hxy⟩
      obtain ⟨y,hy,hxy⟩ := ex
      obtain ⟨z,hz,hxz⟩ := hs x
      exact one_lt_card_iff.mpr ⟨y,z,mem_filter.mpr ⟨mem_union_right _ hy,hxy⟩,
        mem_filter.mpr ⟨mem_union_left _ hz,hxz⟩,fun e => (mem_sdiff.mp (out hy)).2 (e.symm ▸ hz)⟩
    have bound := (G.kDominationNumber_le_of_isKDominating good).trans (card_union_le S (R ∪ U))
    have b₁ := card_union_le R U
    omega
  · let D := T ∪ (R ∪ C)
    have out : R ∪ C ⊆ univ \ S := by
      have sub : A ⊆ univ \ S := sdiff_subset
      exact union_subset (hr.trans (ja.trans sub)) (ca.trans sub)
    have good : G.IsKDominating 2 D := by
      intro x hx
      by_cases xz : x = z
      · subst x
        exact hp.trans (card_le_card (filter_subset_filter _ subset_union_left))
      have xn : x ∉ T := fun h => hx (mem_union_left _ h)
      have xs : x ∉ S := fun h => (mem_insert.mp h).elim xz xn
      have witness : ∃ y ∈ R ∪ C, G.Adj x y := by
        by_cases e : x ∈ B
        · obtain ⟨y,hy,hxy⟩ := covered x e
          exact ⟨y,mem_union_right _ hy,hxy⟩
        have ha : x ∈ A := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,xs⟩,e⟩
        have nc : x ∉ C := fun h => hx (mem_union_right _ (mem_union_right _ h))
        obtain ⟨y,hy,hxy⟩ := cr x (mem_sdiff.mpr ⟨ha,nc⟩)
          (fun h => hx (mem_union_right _ (mem_union_left _ h)))
        exact ⟨y,mem_union_left _ hy,hxy⟩
      obtain ⟨y,hy,hxy⟩ := witness
      obtain ⟨t,ht',hxt⟩ := ht x
      have ny : y ∉ S := (mem_sdiff.mp (out hy)).2
      exact one_lt_card_iff.mpr ⟨y,t,mem_filter.mpr ⟨mem_union_right _ hy,hxy⟩,
        mem_filter.mpr ⟨mem_union_left _ ht',hxt⟩,fun e => ny (mem_insert_of_mem (e.symm ▸ ht'))⟩
    have bound := (G.kDominationNumber_le_of_isKDominating good).trans (card_union_le T (R ∪ C))
    have h := card_union_le R C
    have s : S.card = T.card+1 := card_insert_of_notMem hz
    omega

#print axioms strict_greedy
#print axioms strict_residual
end Fine402
