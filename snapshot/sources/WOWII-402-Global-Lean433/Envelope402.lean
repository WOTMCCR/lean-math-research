import Graph402
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
Extremal refinement. Let I count isolated vertices of the minimum-degree
layer and X vertices with precisely one top-layer neighbor. The top layer
need not be independent: a single isolated vertex in it is enough.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000

namespace Sharp402
open Finset SimpleGraph Upper402
variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

def TopIsolate : Prop :=
  ∃ z ∈ maxLayer G, ∀ w ∈ maxLayer G, ¬ G.Adj z w

theorem neighborhood_bound (z : α) (hz : z ∈ maxLayer G) :
    G.kDominationNumber 2 + G.maxDegree ≤ Fintype.card α + (X G).card +
      ((G.neighborFinset z) ∩ maxLayer G).card := by
  let N := G.neighborFinset z
  let H := maxLayer G
  let D := ((univ \ N) ∪ X G) ∪ (N ∩ H)
  have incl : H ⊆ D := by
    intro x hx
    by_cases hx' : x ∈ N
    · exact mem_union_right _ (mem_inter.mpr ⟨hx',hx⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,hx'⟩))
  have good : G.IsKDominating 2 D := by
    intro x hx
    have hxN : x ∈ N := by
      by_contra e
      exact hx (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,e⟩)))
    have hpos : 0 < (H.filter (G.Adj x)).card :=
      card_pos.mpr ⟨z, mem_filter.mpr ⟨hz,((G.mem_neighborFinset z x).mp hxN).symm⟩⟩
    have hne : (H.filter (G.Adj x)).card ≠ 1 :=
      fun e => hx (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)))
    have hl : 2 ≤ (H.filter (G.Adj x)).card := by omega
    exact hl.trans (card_le_card (filter_subset_filter _ incl))
  have bound := (G.kDominationNumber_le_of_isKDominating good).trans
    (card_union_le ((univ \ N) ∪ X G) (N ∩ H))
  have b := card_union_le (univ \ N) (X G)
  have hn : N.card = G.maxDegree := (G.card_neighborFinset_eq_degree z).trans (mem_filter.mp hz).2
  have hsum := card_sdiff_add_card_eq_card (subset_univ N)
  rw [card_univ, hn] at hsum
  change _ ≤ _ + _ + (N ∩ H).card
  omega

theorem clean_bound (ht : TopIsolate G) :
    G.kDominationNumber 2 + G.maxDegree ≤ Fintype.card α + (X G).card := by
  obtain ⟨z,hz,hno⟩ := ht
  have he : G.neighborFinset z ∩ maxLayer G = ∅ := by
    apply eq_empty_of_forall_notMem
    intro w hw
    have e := mem_inter.mp hw
    exact hno w e.2 ((G.mem_neighborFinset z w).mp e.1)
  simpa only [he,card_empty,add_zero] using neighborhood_bound G z hz

theorem degree_sum [Nontrivial α] (hc : G.Connected)
    (ht : TopIsolate G) (hτ : G.totalDominationNumber = 2) :
    Fintype.card α < 2*G.maxDegree := by
  obtain ⟨D,hd,he,_⟩ := total_min G hc
  obtain ⟨u,v,_,hD⟩ := card_eq_two.mp (he.trans hτ)
  subst D
  have hcover : univ ⊆ G.neighborFinset u ∪ G.neighborFinset v := by
    intro x _
    obtain ⟨y,hy,hxy⟩ := hd x
    rcases mem_insert.mp hy with rfl|h
    · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr hxy.symm)
    · have hy' := mem_singleton.mp h
      subst y
      exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr hxy.symm)
  have s := (card_le_card hcover).trans (card_union_le _ _)
  rw [card_univ,card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at s
  have hu := G.degree_le_maxDegree u
  have hv := G.degree_le_maxDegree v
  by_contra! low
  obtain ⟨z,_,hz⟩ := ht
  obtain ⟨y,hy,hyz⟩ := hd z
  apply hz y _ hyz
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rcases mem_insert.mp hy with hy|hy
  · rw [hy];omega
  · rw [mem_singleton.mp hy];omega

theorem sharp_two [Nontrivial α] (hc : G.Connected)
    (ht : TopIsolate G) (hi : 1 ≤ (I G).card) (hτ : G.totalDominationNumber = 2) :
    2*G.kDominationNumber 2 + 13 ≤ Fintype.card α + 2*rhs G := by
  have := degree_sum G hc ht hτ
  have := clean_bound G ht
  unfold rhs
  omega

theorem all_but_even_three [Nontrivial α] (hc : G.Connected)
    (ht : TopIsolate G) (hi : 1 ≤ (I G).card) :
    2*G.kDominationNumber 2 + 13 ≤ Fintype.card α + 2*rhs G ∨
    (G.totalDominationNumber = 3 ∧ (I G).card = 1 ∧ (X G).card = 0 ∧
      2*G.kDominationNumber 2 = Fintype.card α + 4) := by
  by_cases ht2 : G.totalDominationNumber = 2
  · exact .inl (sharp_two G hc ht hi ht2)
  obtain ⟨D,_,he,h₂⟩ := total_min G hc
  have := total_bound G hc
  unfold rhs
  omega

theorem sharp_odd [Nontrivial α] (hc : G.Connected)
    (ht : TopIsolate G) (hi : 1 ≤ (I G).card) (ho : Fintype.card α % 2 = 1) :
    2*G.kDominationNumber 2 + 13 ≤ Fintype.card α + 2*rhs G := by
  rcases all_but_even_three G hc ht hi with h|⟨_,_,_,h⟩
  · exact h
  · omega

section Construction
open Linear402

theorem top_example {k m : ℕ} (hm : 3 ≤ m) : TopIsolate (Linear402.G k m) := by
  unfold TopIsolate
  rw [high_set hm]
  refine ⟨a k m, by simp [high],?_⟩
  intro x hx
  simp only [high,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl <;> simp [Linear402.G,rel,a,b]

theorem optimal_every_order {n : ℕ} (hn : 13 ≤ n) :
    ∃ k m, Fintype.card (V k m) = n ∧ (Linear402.G k m).Connected ∧
      TopIsolate (Linear402.G k m) ∧ (I (Linear402.G k m)).card = 1 ∧
      (Linear402.G k m).totalDominationNumber = 2 ∧
      (Linear402.G k m).kDominationNumber 2 = rhs (Linear402.G k m) + (n-13)/2 := by
  let t := (n-13)/2
  let r := (n-13)%2
  have hm : 3 ≤ r+3 := by omega
  refine ⟨t+3,r+3,?_,connected _ _,top_example hm,isolates hm,total _ _,?_⟩
  · rw [order]
    unfold t r
    omega
  · rw [right hm,gamma hm]
    unfold t
    omega
end Construction

#print axioms neighborhood_bound
#print axioms clean_bound
#print axioms degree_sum
#print axioms sharp_two
#print axioms all_but_even_three
#print axioms sharp_odd
#print axioms optimal_every_order
end Sharp402

/-!
A rigidity lemma at equality in the extension bound. Every vertex outside F
is paired with an adjacent vertex outside F, by the marriage theorem.
Removing an entire pair by a compatible choice of a neighbor at both ends
would then strictly improve the minimum two-dominating set.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
namespace Pairs402
open SimpleGraph Finset Upper402

variable {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]

structure Pairing (F : Finset α) where
  A : Finset α
  p : ↥A → α
  inj : Function.Injective p
  off : ∀ i, p i ∉ A
  left : ∀ i : ↥A, (i:α) ∉ F
  right : ∀ i, p i ∉ F
  adj : ∀ i : ↥A, G.Adj i (p i)
  cover : ∀ x ∉ F, ∃ i : ↥A, x = (i:α) ∨ x = p i
  size : G.kDominationNumber 2 = F.card + A.card

theorem pairing {F : Finset α} (hf : G.IsKDominating 1 F) (hdeg : ∀ x ∉ F, 2 ≤ G.degree x)
    (heq : 2 * G.kDominationNumber 2 = Fintype.card α + F.card) :
    Nonempty (Pairing G F) := by
  classical
  let sizes : Set ℕ :=
    {n | ∃ S : Finset α, F ⊆ S ∧ G.IsKDominating 2 S ∧ S.card = n}
  have hex : sizes.Nonempty :=
    ⟨_,univ,subset_univ _,by simp [IsKDominating],rfl⟩
  obtain ⟨S,hsub,hs,hsize⟩ := Nat.sInf_mem hex
  have out (x : α) (hx : x ∈ S) (hn : x ∉ F) : ∃ y ∉ S, G.Adj x y := by
    by_contra! bad
    have he : G.IsKDominating 2 (S.erase x) := by
      intro z hz
      by_cases hzx : z = x
      · subst z
        have sub : G.neighborFinset x ⊆ (S.erase x).filter (G.Adj x) := by
          intro y hy
          have hxy := (G.mem_neighborFinset x y).mp hy
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨hxy.ne.symm,Classical.byContradiction fun h => bad y h hxy⟩,hxy⟩
        have := card_le_card sub
        rw [card_neighborFinset_eq_degree] at this
        exact (hdeg x hn).trans this
      · have hzn : z ∉ S := fun h => hz (mem_erase.mpr ⟨hzx,h⟩)
        refine (hs z hzn).trans (card_le_card ?_)
        intro y hy
        obtain ⟨hys,hzy⟩ := mem_filter.mp hy
        have hyx : y ≠ x := by
          rintro rfl
          exact bad z hzn hzy.symm
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hyx,hys⟩,hzy⟩
    have hs' : F ⊆ S.erase x := by
      intro y hy
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,hsub hy⟩
    have hmin : sInf sizes ≤ (S.erase x).card := Nat.sInf_le ⟨_,hs',he,rfl⟩
    exact (not_le_of_gt (card_erase_lt_of_mem hx)) (hsize ▸ hmin)
  let C := F ∪ (univ \ S)
  have hc : G.IsKDominating 2 C := by
    intro x hx
    have hxf : x ∉ F := fun h => hx (mem_union_left _ h)
    have hxs : x ∈ S := by
      by_contra hh
      exact hx (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hh⟩))
    obtain ⟨y,hy,hxy⟩ := out x hxs hxf
    have hne : y ∉ F.filter (G.Adj x) := fun h => hy (hsub (mem_filter.mp h).1)
    have hu : insert y (F.filter (G.Adj x)) ⊆ C.filter (G.Adj x) := by
      apply insert_subset
      · exact mem_filter.mpr ⟨mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hy⟩),hxy⟩
      · exact filter_subset_filter _ subset_union_left
    have hh := card_le_card hu
    rw [card_insert_of_notMem hne] at hh
    exact (Nat.succ_le_succ (hf x hxf)).trans hh
  have b₁ := G.kDominationNumber_le_of_isKDominating hs
  have b₂ := (G.kDominationNumber_le_of_isKDominating hc).trans (card_union_le F (univ \ S))
  have c := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at c
  have hS : S.card = G.kDominationNumber 2 := by omega
  let A := S \ F
  let B := univ \ S
  have hA : A.card + F.card = S.card := card_sdiff_add_card_eq_card hsub
  have hB : B.card = A.card := by change (univ \ S).card = A.card; omega
  let t : ↥A → Finset α := fun i => B.filter (G.Adj i)
  have hall : ∀ U : Finset ↥A, U.card ≤ (U.biUnion t).card := by
    intro U
    let W := U.image (fun i : ↥A => (i:α))
    let L := U.biUnion t
    let D := (S \ W) ∪ L
    have hW : W ⊆ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (mem_sdiff.mp i.property).1
    have inc : F ⊆ D := by
      intro x hx
      refine mem_union_left _ (mem_sdiff.mpr ⟨hsub hx,?_⟩)
      intro hx'
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx'
      exact (mem_sdiff.mp i.property).2 hx
    have ext (i : ↥A) (hi : i ∈ U) (y : α) (hy : y ∉ S) (had : G.Adj i y) : y ∈ D :=
      mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨mem_univ _,hy⟩,had⟩⟩)
    have good : G.IsKDominating 2 D := by
      intro x hx
      by_cases hxs : x ∈ S
      · have hxW : x ∈ W := by
          by_contra hh
          exact hx (mem_union_left _ (mem_sdiff.mpr ⟨hxs,hh⟩))
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hxW
        have hn := (mem_sdiff.mp i.property).2
        obtain ⟨y,hy,hxy⟩ := out i hxs hn
        obtain ⟨z,hz⟩ := card_pos.mp (hf i hn)
        obtain ⟨hzf,hxz⟩ := mem_filter.mp hz
        exact one_lt_card_iff.mpr ⟨y,z,mem_filter.mpr ⟨ext i hi y hy hxy,hxy⟩,
          mem_filter.mpr ⟨inc hzf,hxz⟩,fun e => hy (e.symm ▸ hsub hzf)⟩
      · refine (hs x hxs).trans (card_le_card ?_)
        intro y hy
        obtain ⟨hys,hxy⟩ := mem_filter.mp hy
        refine mem_filter.mpr ⟨mem_union_left _ (mem_sdiff.mpr ⟨hys,?_⟩),hxy⟩
        intro hyW
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hyW
        exact hx (ext i hi x hxs hxy.symm)
    have hb := (G.kDominationNumber_le_of_isKDominating good).trans (card_union_le (S \ W) L)
    have hwc : W.card = U.card := card_image_of_injective _ Subtype.val_injective
    have hw := card_sdiff_add_card_eq_card hW
    change U.card ≤ L.card
    omega
  obtain ⟨p,hp,ht⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  have outside (i : ↥A) : p i ∉ S := (mem_sdiff.mp (mem_filter.mp (ht i)).1).2
  have allB : univ.image p = B := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp (ht i)).1
    · rw [card_image_of_injective _ hp,card_univ,Fintype.card_coe,hB]
  refine ⟨⟨A,p,hp,fun i h => outside i (mem_sdiff.mp h).1,
    fun i => (mem_sdiff.mp i.property).2,fun i h => outside i (hsub h),
    fun i => (mem_filter.mp (ht i)).2,?_,by omega⟩⟩
  intro x hx
  by_cases hxs : x ∈ S
  · exact ⟨⟨x,mem_sdiff.mpr ⟨hxs,hx⟩⟩,Or.inl rfl⟩
  · have hxb : x ∈ B := mem_sdiff.mpr ⟨mem_univ _,hxs⟩
    rw [← allB] at hxb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hxb
    exact ⟨i,Or.inr rfl⟩

#print axioms pairing

namespace Pairing
variable {G} {F : Finset α} (M : Pairing G F)

def Ends (i : ↥M.A) (x : α) := x = (i:α) ∨ x = M.p i

def Good (Q : α → Prop) := ∀ i : ↥M.A, Q i → ¬ Q (M.p i)

open Classical in
noncomputable def pick (Q : α → Prop) (i : ↥M.A) : α :=
  if Q i then i else M.p i

omit [Fintype α] in
theorem picked {Q : α → Prop} (ok : M.Good Q) {x : α} (hx : x ∉ F) (h : Q x) :
    ∃ i : ↥M.A, M.Ends i x ∧ M.pick Q i = x := by
  obtain ⟨i,hi⟩ := M.cover x hx
  refine ⟨i,hi,?_⟩
  rcases hi with rfl|rfl
  · simp [pick,h]
  · have hn : ¬ Q i := fun hh => ok i hh h
    simp [pick,hn]

omit [Fintype α] in
theorem away (i : ↥M.A) {x : α} (hx : M.Ends i x) : x ∉ F := by
  rcases hx with rfl|rfl
  · exact M.left i
  · exact M.right i

omit [Fintype α] in
theorem different {i j : ↥M.A} {x : α} (h : M.Ends i x) (k : M.Ends j x) : i = j := by
  rcases h with rfl|rfl <;> rcases k with e|e
  · exact Subtype.ext e
  · exact False.elim (M.off j (e ▸ i.property))
  · exact False.elim (M.off i (e.symm ▸ j.property))
  · exact M.inj e

omit [Fintype α] in
theorem mate {i : ↥M.A} {x : α} (hx : M.Ends i x) :
    ∃ y, M.Ends i y ∧ G.Adj x y := by
  rcases hx with rfl|rfl
  · exact ⟨_,.inr rfl,M.adj i⟩
  · exact ⟨_,.inl rfl,(M.adj i).symm⟩

omit [Fintype α] in
theorem adjacent {Q : α → Prop} {i : ↥M.A} {x : α} (hx : M.Ends i x)
    (hne : M.pick Q i ≠ x) : G.Adj x (M.pick Q i) := by
  unfold pick at hne ⊢
  split_ifs at hne ⊢ <;> rcases hx with rfl|rfl
  · exact False.elim (hne rfl)
  · exact (M.adj i).symm
  · exact M.adj i
  · exact False.elim (hne rfl)

omit [Fintype α] in
theorem pick_away (Q : α → Prop) (i : ↥M.A) : M.pick Q i ∉ F := by
  unfold pick
  split
  · exact M.left i
  · exact M.right i

omit [Fintype α] in
theorem two {D : Finset α} {x y z : α} (hy : y ∈ D) (hz : z ∈ D)
    (hxy : G.Adj x y) (hxz : G.Adj x z) (hne : y ≠ z) :
    2 ≤ (D.filter (G.Adj x)).card :=
  one_lt_card_iff.mpr ⟨y,z,mem_filter.mpr ⟨hy,hxy⟩,mem_filter.mpr ⟨hz,hxz⟩,hne⟩

omit [Fintype α] in
theorem cancel (hf : G.IsTotalDominating F)
    {Q : α → Prop} (ok : M.Good Q) (i : ↥M.A)
    (avoid : ∀ x, M.Ends i x → ¬Q x)
    (both : ∀ x, M.Ends i x → 2 ≤ (F.filter (G.Adj x)).card ∨
      ∃ u ∉ F, Q u ∧ G.Adj x u) : False := by
  classical
  let C := univ.erase i
  let D := F ∪ C.image (M.pick Q)
  have good : G.IsKDominating 2 D := by
    intro x hx
    have hn : x ∉ F := fun e => hx (mem_union_left _ e)
    obtain ⟨y,hy,hxy⟩ := hf x
    have use (z : α) (hz : z ∉ F) (hD : z ∈ D) (hxz : G.Adj x z) :
        2 ≤ (D.filter (G.Adj x)).card :=
      two (mem_union_left _ hy) hD hxy hxz (fun e => hz (e ▸ hy))
    obtain ⟨j,hj⟩ := M.cover x hn
    by_cases hji : j = i
    · subst j
      rcases both x hj with h|⟨z,hz,hq,hxz⟩
      · exact h.trans (card_le_card (filter_subset_filter _ subset_union_left))
      obtain ⟨k,hk,r⟩ := M.picked ok hz hq
      have hki : k ≠ i := by rintro rfl; exact avoid z hk hq
      exact use z hz (mem_union_right _ (mem_image.mpr
        ⟨k,mem_erase.mpr ⟨hki,mem_univ _⟩,r⟩)) hxz
    · have hd : M.pick Q j ∈ D := mem_union_right _ (mem_image_of_mem _
        (mem_erase.mpr ⟨hji,mem_univ _⟩))
      exact use _ (M.pick_away Q j) hd (M.adjacent hj (fun e => hx (e ▸ hd)))
  have bound := (G.kDominationNumber_le_of_isKDominating good).trans
    (card_union_le F (C.image (M.pick Q)))
  have hsmall : (C.image (M.pick Q)).card < M.A.card := by
    have h := card_erase_lt_of_mem (mem_univ i)
    rw [card_univ,Fintype.card_coe] at h
    exact lt_of_le_of_lt card_image_le h
  have hsize := M.size
  omega

#print axioms cancel

omit [Fintype α] in
theorem remove [DecidableEq α] (hf : G.IsTotalDominating F)
    {w : α} (hw : w ∈ F) {Q : α → Prop} (ok : M.Good Q)
    (extra : ∃ u ∉ F, Q u ∧ G.Adj w u)
    (covered : ∀ x ∉ F, ¬ Q x → ∃ y ∈ F, y ≠ w ∧ G.Adj x y) : False := by
  let D := (F.erase w) ∪ univ.image (M.pick Q)
  have good : G.IsKDominating 2 D := by
    intro x hx
    by_cases ex : x = w
    · subst x
      obtain ⟨y,hy,hy'⟩ := hf w
      obtain ⟨u,hu,hqu,hwu⟩ := extra
      obtain ⟨i,_,hi⟩ := M.picked ok hu hqu
      have hD : u ∈ D := mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,hi⟩)
      exact two (mem_union_left _ (mem_erase.mpr ⟨hy'.ne.symm,hy⟩)) hD hy' hwu
        (fun e => hu (e ▸ hy))
    · have hn : x ∉ F := fun h => hx (mem_union_left _ (mem_erase.mpr ⟨ex,h⟩))
      have nq : ¬ Q x := by
        intro h
        obtain ⟨i,_,hi⟩ := M.picked ok hn h
        exact hx (mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,hi⟩))
      obtain ⟨y,hy,hy',hxy⟩ := covered x hn nq
      obtain ⟨i,hi⟩ := M.cover x hn
      have hd : M.pick Q i ∈ D := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
      exact two (mem_union_left _ (mem_erase.mpr ⟨hy',hy⟩)) hd hxy
        (M.adjacent hi (fun e => hx (e ▸ hd))) (fun e => M.pick_away Q i (e ▸ hy))
  have bound := (G.kDominationNumber_le_of_isKDominating good).trans
    (card_union_le (F.erase w) (univ.image (M.pick Q)))
  have hsmall : (univ.image (M.pick Q)).card ≤ M.A.card := by
    simpa only [card_univ,Fintype.card_coe] using
      card_image_le (s:=univ) (f:=M.pick Q)
  have hlt := card_erase_lt_of_mem hw
  have hsize := M.size
  omega

#print axioms remove

end Pairing
end Pairs402

/-!
The exact additive envelope of WOWII 402 when the maximum-degree layer is
independent and the minimum-degree layer has an isolated vertex.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace Exact402
open SimpleGraph Finset Upper402 Sharp402 Pairs402
variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

def IndependentTop : Prop := ∀ x ∈ maxLayer G, ∀ y ∈ maxLayer G, ¬ G.Adj x y

omit [DecidableEq α] in
theorem top_isolate [Nonempty α] (hind : IndependentTop G) : TopIsolate G := by
  obtain ⟨x,hx⟩ := G.exists_maximal_degree_vertex
  have h : x ∈ maxLayer G := mem_filter.mpr ⟨mem_univ _,hx.symm⟩
  exact ⟨x,h,hind x h⟩

theorem other_high (hX : (X G).card = 0) {x w : α}
    (hw : w ∈ maxLayer G) (hac : G.Adj x w) : ∃ u ∈ maxLayer G, u ≠ w ∧ G.Adj x u := by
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
      exact ⟨hw,hac⟩
  exact (not_lt_of_ge hX.le) (card_pos.mpr ⟨x,hmem⟩)

theorem five (hsize : 13 ≤ Fintype.card α) {T : Finset α}
    (ht : G.IsTotalDominating T) (h3 : T.card = 3) : 5 ≤ G.maxDegree := by
  have cover : univ ⊆ T.biUnion (fun y => G.neighborFinset y) := by
    intro x _
    obtain ⟨y,hy,hxy⟩ := ht x
    exact mem_biUnion.mpr ⟨y,hy,(G.mem_neighborFinset _ _).mpr hxy.symm⟩
  have b := (card_le_card cover).trans card_biUnion_le
  have e : ∑ y ∈ T, (G.neighborFinset y).card ≤ ∑ _ ∈ T, G.maxDegree :=
    sum_le_sum (fun y _ => by rw [card_neighborFinset_eq_degree];exact G.degree_le_maxDegree y)
  rw [sum_const,smul_eq_mul,h3] at e
  rw [card_univ] at b
  omega

theorem top_in {F : Finset α} (M : Pairing G F) (hf : G.IsTotalDominating F)
    (hfour : F.card = 4) (hfive : 5 ≤ G.maxDegree) (hX : (X G).card = 0)
    (hind : IndependentTop G) {w : α} (hw : w ∈ F) (hmax : w ∈ maxLayer G) : False := by
  let P := fun x : α => x ∉ F ∧ ∀ y ∈ F, G.Adj x y → y = w
  have adj (x : α) (hp : P x) : G.Adj x w := by
    obtain ⟨y,hy,hxy⟩ := hf x
    exact (hp.2 y hy hxy) ▸ hxy
  have ok : M.Good P := by
    intro i hi hj
    have both (x : α) (hx : M.Ends i x) : P x := by
      rcases hx with rfl|rfl
      · exact hi
      · exact hj
    have sep : M.Good (fun x => x ∈ maxLayer G) :=
      fun j h₁ h₂ => hind _ h₁ _ h₂ (M.adj j)
    apply M.cancel hf sep i
    · intro x hx h
      exact hind x h _ hmax (adj x (both x hx))
    intro x hx
    have hpx := both x hx
    obtain ⟨u,hu,hne,hxu⟩ := other_high G hX hmax (adj x hpx)
    exact Or.inr ⟨u,fun h => hne (hpx.2 u h hxu),hu,hxu⟩
  have covers (x : α) (hx : x ∉ F) (hn : ¬ P x) :
      ∃ y ∈ F, y ≠ w ∧ G.Adj x y := by
    by_contra! bad
    exact hn ⟨hx,fun y hy hxy => by by_contra he;exact bad y hy he hxy⟩
  by_cases h : ∃ x, P x
  · obtain ⟨x,hx⟩ := h
    exact M.remove hf hw ok ⟨x,hx.1,hx,(adj x hx).symm⟩ covers
  have ex : ∃ u ∉ F, G.Adj w u := by
    by_contra! bad
    have hs : G.neighborFinset w ⊆ F := by
      intro x hx
      by_contra e
      exact bad x e ((G.mem_neighborFinset w x).mp hx)
    have e := card_le_card hs
    rw [card_neighborFinset_eq_degree,(mem_filter.mp hmax).2] at e
    omega
  obtain ⟨u,hu,hwu⟩ := ex
  have single : M.Good (fun x => x = u) :=
    fun i e f => (M.adj i).ne (e.trans f.symm)
  exact M.remove hf hw single ⟨u,hu,rfl,hwu⟩
    (fun x hx _ => covers x hx (fun p => h ⟨x,p⟩))

theorem large_pair {F : Finset α} (M : Pairing G F) (hf : G.IsTotalDominating F)
    {z y t : α} {i : ↥M.A} (hz : M.Ends i z) (hy : M.Ends i y) (hzy : G.Adj z y)
    (hbig : 5 ≤ G.degree z) (ht : t ∉ F) (htz : t ≠ z) (hyt : G.Adj y t) : False := by
  have both (x : α) (hx : M.Ends i x) : x = z ∨ x = y := by
    rcases hz with rfl|rfl <;> rcases hy with rfl|rfl
    · exact False.elim (hzy.ne rfl)
    · exact hx
    · exact Or.symm hx
    · exact False.elim (hzy.ne rfl)
  have ht' : ¬ M.Ends i t := by
    intro h
    rcases both t h with rfl|rfl
    · exact htz rfl
    · exact hyt.ne rfl
  by_cases b : 2 ≤ (F.filter (G.Adj z)).card
  · have single : M.Good (fun x => x = t) :=
      fun j e f => (M.adj j).ne (e.trans f.symm)
    apply M.cancel hf single i
    · rintro x hx rfl
      exact ht' hx
    intro x hx
    rcases both x hx with rfl|rfl
    · exact Or.inl b
    · exact Or.inr ⟨t,ht,rfl,hyt⟩
  obtain ⟨j,hj⟩ := M.cover t ht
  have ex : ∃ u ∉ F, G.Adj z u ∧ u ≠ y ∧ ¬ M.Ends j u := by
    by_contra! bad
    let E : Finset α := {y,(j : α),M.p j}
    have hsub : G.neighborFinset z ⊆ (F.filter (G.Adj z)) ∪ E := by
      intro u hu
      have hzu := (G.mem_neighborFinset _ _).mp hu
      by_cases huf : u ∈ F
      · exact mem_union_left _ (mem_filter.mpr ⟨huf,hzu⟩)
      apply mem_union_right
      by_cases e : u = y
      · exact mem_insert.mpr (Or.inl e)
      have en := bad u huf hzu e
      simpa only [E,mem_insert,mem_singleton,e,false_or] using
        (show u = (j : α) ∨ u = M.p j from en)
    have he : E.card ≤ 3 := by
      have hpair : ({(j : α),M.p j} : Finset α).card ≤ 2 :=
        (card_insert_le _ _).trans (by simp)
      exact (card_insert_le _ _).trans (by omega)
    have bound := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree] at bound
    omega
  obtain ⟨u,hu,hzu,huy,hu'⟩ := ex
  have hnot : ¬ M.Ends i u := by
    intro h
    rcases both u h with h|h
    · exact hzu.ne h.symm
    · exact huy h
  let Q := fun x => x = t ∨ x = u
  have ok : M.Good Q := by
    intro k h₁ h₂
    rcases h₁ with e|e <;> rcases h₂ with f|f
    · exact (M.adj k).ne (e.trans f.symm)
    · have hkj := M.different (i:=k) (.inl e.symm) (j:=j) hj
      exact hu' (hkj ▸ (show M.Ends k u from .inr f.symm))
    · have hkj := M.different (i:=k) (.inr f.symm) (j:=j) hj
      exact hu' (hkj ▸ (show M.Ends k u from .inl e.symm))
    · exact (M.adj k).ne (e.trans f.symm)
  apply M.cancel hf ok i
  · intro x hx h
    rcases h with rfl|rfl
    · exact ht' hx
    · exact hnot hx
  intro x hx
  rcases both x hx with rfl|rfl
  · exact Or.inr ⟨u,hu,Or.inr rfl,hzu⟩
  · exact Or.inr ⟨t,ht,Or.inl rfl,hyt⟩

theorem no_exception [Nonempty α] {F : Finset α} (M : Pairing G F) (hf : G.IsTotalDominating F)
    (hfour : F.card = 4) (hfive : 5 ≤ G.maxDegree) (hX : (X G).card = 0)
    (hind : IndependentTop G) : False := by
  have low (x : α) (hx : x ∈ maxLayer G) : x ∉ F :=
    fun h => top_in G M hf hfour hfive hX hind h hx
  obtain ⟨z,hz⟩ := G.exists_maximal_degree_vertex
  have hmax : z ∈ maxLayer G := mem_filter.mpr ⟨mem_univ _,hz.symm⟩
  obtain ⟨i,hi⟩ := M.cover z (low z hmax)
  obtain ⟨y,hy,hzy⟩ := M.mate (i:=i) (x:=z) hi
  obtain ⟨t,ht,htz,hyt⟩ := other_high G hX hmax hzy.symm
  exact large_pair G M hf (i:=i) hi hy hzy (hz ▸ hfive) (low t ht) htz hyt

theorem envelope (hsize : 13 ≤ Fintype.card α) (hc : G.Connected)
    (hind : IndependentTop G) (hi : 1 ≤ (I G).card) :
    2 * G.kDominationNumber 2 + 13 ≤ Fintype.card α + 2 * rhs G := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases all_but_even_three G hc (top_isolate G hind) hi with h|⟨hτ,hI,hX,he⟩
  · exact h
  obtain ⟨D,hd,hd',_⟩ := total_min G hc
  have hf : G.IsKDominating 1 (D ∪ I G) := by
    intro x _
    obtain ⟨y,hy,hxy⟩ := hd x
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_union_left _ hy,hxy⟩⟩
  have hdeg : ∀ x ∉ D ∪ I G, 1 + 1 ≤ G.degree x := by
    intro x hx
    by_contra! hlow
    have hm := hc.preconnected.minDegree_pos_of_nontrivial
    have hle := G.minDegree_le_degree x
    have hmin : x ∈ minLayer G := mem_filter.mpr ⟨mem_univ _,by omega⟩
    apply hx
    apply mem_union_right
    unfold I
    rw [mem_filter]
    refine ⟨hmin,?_⟩
    intro y hy hxy
    have hdg := (mem_filter.mp hy).2
    obtain ⟨z,hz,hyz⟩ := hd y
    have hzx : z ≠ x := by
      rintro rfl
      exact hx (mem_union_left _ hz)
    have h2 : 1 < (G.neighborFinset y).card :=
      one_lt_card_iff.mpr ⟨z,x,(G.mem_neighborFinset y z).mpr hyz,(G.mem_neighborFinset y x).mpr hxy.symm,hzx⟩
    rw [card_neighborFinset_eq_degree] at h2
    omega
  have hb := extension_bound G hf hdeg
  change 2 * G.kDominationNumber 2 ≤ Fintype.card α + (D ∪ I G).card at hb
  have bound := card_union_le D (I G)
  have hfour : (D ∪ I G).card = 4 := by omega
  obtain ⟨M⟩ := pairing G hf hdeg (by omega)
  have htotal : G.IsTotalDominating ((D ∪ I G : Finset α) : Set α) := by
    intro x
    obtain ⟨y,hy,hxy⟩ := hd x
    exact ⟨y,mem_union_left _ hy,hxy⟩
  exact False.elim (no_exception G M htotal hfour (five G hsize hd (hd'.trans hτ)) hX hind)

theorem bound (hsize : 13 ≤ Fintype.card α) (hc : G.Connected)
    (hind : IndependentTop G) (hi : 1 ≤ (I G).card) :
    G.kDominationNumber 2 ≤ rhs G + (Fintype.card α - 13) / 2 := by
  have := envelope G hsize hc hind hi
  omega

section Construction
open Linear402

theorem high_independent {k m : ℕ} (hm : 3 ≤ m) :
    IndependentTop (Linear402.G k m) := by
  unfold IndependentTop
  rw [high_set hm]
  intro x hx y hy
  simp only [high,mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [Linear402.G,rel,a,b]

theorem attained {n : ℕ} (hn : 13 ≤ n) :
    ∃ k m, Fintype.card (V k m) = n ∧ (Linear402.G k m).Connected ∧
      IndependentTop (Linear402.G k m) ∧ (I (Linear402.G k m)).card = 1 ∧
      (Linear402.G k m).totalDominationNumber = 2 ∧
      (Linear402.G k m).kDominationNumber 2 = rhs (Linear402.G k m) + (n-13)/2 := by
  let t := (n-13)/2
  let r := (n-13)%2
  have hm : 3 ≤ r+3 := by omega
  refine ⟨t+3,r+3,?_,connected _ _,high_independent hm,isolates hm,total _ _,?_⟩
  · rw [order]
    unfold t r
    omega
  · rw [right hm,gamma hm]
    unfold t
    omega
end Construction

#print axioms top_isolate
#print axioms other_high
#print axioms five
#print axioms top_in
#print axioms large_pair
#print axioms no_exception
#print axioms envelope
#print axioms bound
#print axioms attained
end Exact402
