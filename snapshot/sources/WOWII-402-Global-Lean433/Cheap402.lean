import Graph402
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
A useful partial domination estimate. Outside a total dominating set S, mark
vertices which already have at least two neighbors in S as free. For the
remaining vertices, dominate the non-isolates at half cost. To cover isolated
targets, select a free vertex whenever it covers at least two. Once that is no
longer possible, distinct targets have disjoint free neighborhoods.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

namespace Cheap402
open Finset SimpleGraph Upper402
variable {α : Type*} [DecidableEq α] (G : SimpleGraph α)

def Covers (A D : Finset α) : Prop := ∀ x ∈ A, x ∉ D → ∃ y ∈ D, G.Adj x y

theorem half (A : Finset α) (hc : ∀ x ∈ A, ∃ y ∈ A, G.Adj x y) :
    ∃ D ⊆ A, Covers G A D ∧ 2 * D.card ≤ A.card := by
  let sizes : Set ℕ := {n | ∃ D ⊆ A, Covers G A D ∧ D.card = n}
  have hex : sizes.Nonempty := ⟨_,A,Subset.rfl,fun _ hx hn => False.elim (hn hx),rfl⟩
  obtain ⟨D,hs,hd,he⟩ := Nat.sInf_mem hex
  have compl : Covers G A (A \ D) := by
    intro x hx hn
    have hxD : x ∈ D := by
      by_contra e
      exact hn (mem_sdiff.mpr ⟨hx,e⟩)
    by_contra! bad
    have good : Covers G A (D.erase x) := by
      intro y hy hyD
      by_cases e : y = x
      · subst y
        obtain ⟨z,hz,hxz⟩ := hc x hx
        have hzD : z ∈ D := by
          by_contra hh
          exact bad z (mem_sdiff.mpr ⟨hz,hh⟩) hxz
        exact ⟨z,mem_erase.mpr ⟨hxz.ne.symm,hzD⟩,hxz⟩
      · have hy' : y ∉ D := fun h => hyD (mem_erase.mpr ⟨e,h⟩)
        obtain ⟨z,hz,hyz⟩ := hd y hy hy'
        have hzx : z ≠ x := by rintro rfl;exact bad y (mem_sdiff.mpr ⟨hy,hy'⟩) hyz.symm
        exact ⟨z,mem_erase.mpr ⟨hzx,hz⟩,hyz⟩
    have hmin : sInf sizes ≤ (D.erase x).card :=
      Nat.sInf_le ⟨_,(erase_subset _ _).trans hs,good,rfl⟩
    have := card_erase_lt_of_mem hxD
    omega
  have hc' := card_sdiff_add_card_eq_card hs
  by_cases h : 2*D.card ≤ A.card
  · exact ⟨D,hs,hd,h⟩
  · exact ⟨_,sdiff_subset,compl,by omega⟩

variable [DecidableRel G.Adj]

theorem greedy (B C E : Finset α)
    (hne : ∀ x ∈ C, 1 ≤ (B.filter (G.Adj x)).card)
    (htwo : ∀ x ∈ C, x ∉ E → 2 ≤ (B.filter (G.Adj x)).card) :
    ∃ D ⊆ B ∪ C, Covers G C D ∧ 4 * D.card ≤ 2 * C.card + B.card + E.card := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    by_cases choice : ∃ b ∈ B, 2 ≤ (C.filter (G.Adj b)).card
    · obtain ⟨b,hb,h2⟩ := choice
      let U := C.filter (G.Adj b)
      have hs : U ⊆ C := filter_subset _ _
      have hsub : C \ U ⊆ C := sdiff_subset
      have hcard := card_sdiff_add_card_eq_card hs
      change 2 ≤ U.card at h2
      have hss : C \ U ⊂ C := ⟨hsub,fun e => by have := card_le_card e; omega⟩
      obtain ⟨D,hd,hcov,hbnd⟩ := ih _ hss
        (fun x hx => hne x (hsub hx)) (fun x hx => htwo x (hsub hx))
      refine ⟨insert b D,insert_subset (mem_union_left _ hb) (hd.trans (union_subset_union_right hsub)),?_,?_⟩
      · intro x hx hn
        by_cases hxu : x ∈ U
        · exact ⟨b,mem_insert_self _ _,(mem_filter.mp hxu).2.symm⟩
        obtain ⟨y,hy,hxy⟩ := hcov x (mem_sdiff.mpr ⟨hx,hxu⟩) (fun e => hn (mem_insert_of_mem e))
        exact ⟨y,mem_insert_of_mem hy,hxy⟩
      · have := card_insert_le b D
        omega
    · push Not at choice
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
      have lower : ∑ _ ∈ C, (2 : ℕ) ≤ ∑ x ∈ C, ((N x).card + if x ∈ E then 1 else 0) := by
        refine sum_le_sum (fun x hx => ?_)
        by_cases e : x ∈ E
        · rw [if_pos e]
          exact Nat.succ_le_succ (hne x hx)
        · rw [if_neg e,Nat.add_zero]
          exact htwo x hx e
      rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,Nat.mul_one] at lower
      have hcnt : (C.filter (fun x => x ∈ E)).card ≤ E.card :=
        card_le_card (fun _ h => (mem_filter.mp h).2)
      exact ⟨C,subset_union_right,fun _ hx hn => False.elim (hn hx),by omega⟩

#print axioms half
#print axioms greedy

variable [Fintype α]

def free (S : Finset α) := (univ \ S).filter fun x => 2 ≤ (S.filter (G.Adj x)).card
def need (S : Finset α) := (univ \ S) \ free G S
def isolated (S : Finset α) := (need G S).filter fun x => ∀ y ∈ need G S, ¬ G.Adj x y
def small (S : Finset α) := S.filter fun x => G.degree x = 2
def excepts (S : Finset α) :=
  I G ∪ (small G S).biUnion (fun x => G.neighborFinset x)

theorem except_count (S : Finset α) :
    (excepts G S).card ≤ (I G).card + 2 * (small G S).card := by
  refine (card_union_le _ _).trans (Nat.add_le_add_left ?_ _)
  rw [Nat.mul_comm]
  exact card_biUnion_le_card_mul _ _ _ (fun x hx => by
    rw [card_neighborFinset_eq_degree,(mem_filter.mp hx).2])

theorem needs (S : Finset α) (x : α) (hx : x ∈ need G S) :
    x ∉ S ∧ (S.filter (G.Adj x)).card ≤ 1 := by
  have h := mem_sdiff.mp hx
  exact ⟨(mem_sdiff.mp h.1).2, Nat.le_of_not_gt (fun e => h.2 (mem_filter.mpr ⟨h.1,e⟩))⟩

theorem isolated_bound (S : Finset α) (x : α) (hx : x ∈ isolated G S) :
    G.degree x ≤ 1 + ((free G S).filter (G.Adj x)).card := by
  have sub : G.neighborFinset x ⊆ S.filter (G.Adj x) ∪ (free G S).filter (G.Adj x) := by
    intro y hy
    have hxy := (G.mem_neighborFinset _ _).mp hy
    by_cases h : y ∈ S
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hxy⟩)
    have hy' : y ∈ free G S := by
      by_contra e
      exact (mem_filter.mp hx).2 y (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,h⟩,e⟩) hxy
    exact mem_union_right _ (mem_filter.mpr ⟨hy',hxy⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_neighborFinset_eq_degree] at h
  exact h.trans (Nat.add_le_add_right (needs G S x (mem_filter.mp hx).1).2 _)

theorem isolated_two (δ : 2 ≤ G.minDegree) (S : Finset α) (x : α)
    (hx : x ∈ isolated G S) (he : x ∉ excepts G S) :
    2 ≤ ((free G S).filter (G.Adj x)).card := by
  by_contra! low
  have h := isolated_bound G S x hx
  have dx := G.minDegree_le_degree x
  have hmin : x ∈ minLayer G := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have outside : x ∉ S := (needs G S x (mem_filter.mp hx).1).1
  have hx' : x ∉ I G := fun h' => he (mem_union_left _ h')
  have adj : ∃ y ∈ minLayer G, G.Adj x y := by
    by_contra! e
    exact hx' (mem_filter.mpr ⟨hmin,e⟩)
  obtain ⟨y,hy,hxy⟩ := adj
  have dy := (mem_filter.mp hy).2
  have ys : y ∈ S := by
    by_contra bad
    have yf : y ∈ free G S := by
      by_contra e
      exact (mem_filter.mp hx).2 y (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,bad⟩,e⟩) hxy
    have hsub : insert x (S.filter (G.Adj y)) ⊆ G.neighborFinset y := by
      refine insert_subset ((G.mem_neighborFinset _ _).mpr hxy.symm) ?_
      exact fun _ hz => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hz).2
    have hcard := card_le_card hsub
    have hn : x ∉ S.filter (G.Adj y) := fun h' => outside (mem_filter.mp h').1
    rw [card_insert_of_notMem hn,card_neighborFinset_eq_degree] at hcard
    have := (mem_filter.mp yf).2
    omega
  exact he (mem_union_right _ (mem_biUnion.mpr ⟨y,mem_filter.mpr ⟨ys,by omega⟩,
    (G.mem_neighborFinset _ _).mpr hxy.symm⟩))

theorem residual (δ : 2 ≤ G.minDegree) (S : Finset α) (hs : G.IsTotalDominating S) :
    4 * G.kDominationNumber 2 + (free G S).card ≤
      2 * Fintype.card α + 2 * S.card + (I G).card + 2 * (small G S).card := by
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
  have hne : ∀ x ∈ C, 1 ≤ (B.filter (G.Adj x)).card := by
    intro x hx
    have h := isolated_bound G S x hx
    have hδ := G.minDegree_le_degree x
    change 1 ≤ ((free G S).filter (G.Adj x)).card
    omega
  obtain ⟨R,hr,cr,br⟩ := half G J jgood
  obtain ⟨U,hu,cu,bu⟩ := greedy G B C (excepts G S) hne (isolated_two G δ S)
  let D := S ∪ (R ∪ U)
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
  have b₂ := except_count G S
  have b₃ : J.card + C.card = A.card := card_sdiff_add_card_eq_card ca
  have b₄ : A.card + B.card = (univ \ S).card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have b₅ := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at b₅
  change 4 * G.kDominationNumber 2 + B.card ≤ _
  omega

#print axioms residual

theorem high_estimate [Nonempty α] (hΔ : 3 ≤ G.maxDegree) (T : Finset α)
    (ht : G.IsTotalDominating T) :
    ∃ S : Finset α, G.IsTotalDominating S ∧ S.card ≤ T.card + 1 ∧
      (small G S).card ≤ (small G T).card ∧
      G.maxDegree ≤ S.card + (X G).card + (free G S).card := by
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
    refine ⟨T,ht,by omega,le_rfl,use z hm T ?_⟩
    intro y hy hzy he
    have pos : 0 < ((maxLayer G).filter (G.Adj y)).card :=
      card_pos.mpr ⟨z,mem_filter.mpr ⟨hm,hzy.symm⟩⟩
    have ne : ((maxLayer G).filter (G.Adj y)).card ≠ 1 :=
      fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩)
    have two : 2 ≤ ((maxLayer G).filter (G.Adj y)).card := by omega
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hy⟩,
      two.trans (card_le_card (filter_subset_filter _ inc))⟩
  obtain ⟨z,hz,hzt⟩ := not_subset.mp inc
  have sub : small G (insert z T) ⊆ small G T := by
    intro x hx
    obtain ⟨hxs,h2⟩ := mem_filter.mp hx
    rcases mem_insert.mp hxs with e|e
    · subst x
      have := (mem_filter.mp hz).2
      omega
    · exact mem_filter.mpr ⟨e,h2⟩
  have total : G.IsTotalDominating ((insert z T : Finset α) : Set α) := by
    intro x
    obtain ⟨y,hy,hxy⟩ := ht x
    exact ⟨_,mem_insert_of_mem hy,hxy⟩
  refine ⟨_,total,card_insert_le _ _,card_le_card sub,use z hz _ ?_⟩
  intro y hy hzy _
  obtain ⟨u,hu,hyu⟩ := ht y
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hy⟩,
    one_lt_card_iff.mpr ⟨z,u,mem_filter.mpr ⟨mem_insert_self _ _,hzy.symm⟩,
      mem_filter.mpr ⟨mem_insert_of_mem hu,hyu⟩,fun e => hzt (e.symm ▸ hu)⟩⟩

theorem degree_budget (T : Finset α) (ht : G.IsTotalDominating T) :
    Fintype.card α ≤ (T.card - (small G T).card) * G.maxDegree + 2 * (small G T).card := by
  let L := small G T
  let H := T \ L
  let N := fun x => G.neighborFinset x
  have sub : univ ⊆ H.biUnion N ∪ L.biUnion N := by
    intro x _
    obtain ⟨y,hy,hxy⟩ := ht x
    have h : x ∈ N y := (G.mem_neighborFinset _ _).mpr hxy.symm
    by_cases e : y ∈ L
    · exact mem_union_right _ (mem_biUnion.mpr ⟨y,e,h⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨hy,e⟩,h⟩)
  have a : (H.biUnion N).card ≤ H.card * G.maxDegree :=
    card_biUnion_le_card_mul H N _ (fun x _ => by
      unfold N;rw [card_neighborFinset_eq_degree];exact G.degree_le_maxDegree x)
  have b : (L.biUnion N).card ≤ L.card * 2 :=
    card_biUnion_le_card_mul L N _ (fun x hx => by
      unfold N;rw [card_neighborFinset_eq_degree,(mem_filter.mp hx).2])
  have h := ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add a b)
  have c : H.card = T.card - L.card := card_sdiff_of_subset (filter_subset _ _)
  rw [card_univ,c,Nat.mul_comm L.card 2] at h
  exact h

theorem core [Nontrivial α] (hc : G.Connected) (δ : 2 ≤ G.minDegree)
    (hΔ : 3 ≤ G.maxDegree) :
    ∃ r l : ℕ, r + l = G.totalDominationNumber ∧
      Fintype.card α ≤ r * G.maxDegree + 2*l ∧
      4 * G.kDominationNumber 2 + G.maxDegree + 5*r + 3*l +
        7*((I G).card + (X G).card) ≤ 2*Fintype.card α + 4*rhs G + 3 := by
  obtain ⟨T,ht,htc,_⟩ := total_min G hc
  obtain ⟨S,hs,hsn,hsl,hb⟩ := high_estimate G hΔ T ht
  have e := residual G δ S hs
  have l : (small G T).card ≤ T.card := card_filter_le _ _
  refine ⟨T.card - (small G T).card,(small G T).card,by omega,degree_budget G T ht,?_⟩
  unfold rhs
  omega

#print axioms high_estimate
#print axioms degree_budget
#print axioms core

theorem quadratic {n r l d : ℕ} (hn : 13 ≤ n) (hd : 3 ≤ d) (h : n ≤ r*d+2*l) :
    Nat.sqrt (20*n) ≤ d+5*r+3*l := by
  have cross : 40*l ≤ 6*(d+5*r)*l+9*l^2 := by
    by_cases e : r = 0
    · subst r
      simp only [zero_mul] at h
      have hl : 5 ≤ l := by omega
      nlinarith [Nat.mul_le_mul_right l hl]
    · have hh : 7 ≤ d+5*r := by omega
      nlinarith [Nat.mul_le_mul_right l hh]
  have basic : 20*(r*d) ≤ (d+5*r)^2 := by
    have e : 20*((r:ℤ)*d) ≤ ((d:ℤ)+5*r)^2 := by nlinarith [sq_nonneg ((d:ℤ)-5*r)]
    exact_mod_cast e
  have sq : 20*n ≤ (d+5*r+3*l)^2 := by
    nlinarith
  simpa only [Nat.sqrt_eq'] using Nat.sqrt_le_sqrt sq

theorem no_leaves (hc : G.Connected) (hn : 13 ≤ Fintype.card α) (δ : 2 ≤ G.minDegree) :
    4 * G.kDominationNumber 2 + Nat.sqrt (20*Fintype.card α) ≤
      2*Fintype.card α + 4*rhs G + 3 := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases hd : 3 ≤ G.maxDegree
  · obtain ⟨r,l,_,h,b⟩ := core G hc δ hd
    have := quadratic hn hd h
    omega
  obtain ⟨T,ht,htc,_⟩ := total_min G hc
  have h := degree_budget G T ht
  have low := Nat.mul_le_mul_left (T.card - (small G T).card) (show G.maxDegree ≤ 2 by omega)
  have cnt : (small G T).card ≤ T.card := card_filter_le _ _
  have b := total_bound G hc
  have weak : Nat.sqrt (20*Fintype.card α) ≤ 2 * Fintype.card α := by
    have sq : 20*Fintype.card α ≤ (2*Fintype.card α)^2 := by nlinarith
    simpa only [Nat.sqrt_eq'] using Nat.sqrt_le_sqrt sq
  unfold rhs
  omega

#print axioms quadratic
#print axioms no_leaves
end Cheap402
