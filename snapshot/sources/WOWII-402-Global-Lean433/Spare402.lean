import Image402

/-! Each assigned peak must meet a spare vertex. As there are just two
spares, one of them may be dropped from the new 2-dominating set. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2100000

namespace Global402
open Finset SimpleGraph Upper402 Stop402
variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
namespace Axis.Frame.Tight.Corner
variable {C : Axis G} {F : C.Frame} {T : F.Tight} (Q : T.Corner)
include Q

theorem spare (bad : G.maxDegree ≤ G.kDominationNumber 2)
    {M : Finset α} (size : M.card = T.U.card)
    {y : α} (yw : y ∈ F.W) (ym : y ∈ M) (yh : y ∈ maxLayer G)
    {x : α} (hx : x ∈ T.U) (xy : G.Adj x y) :
    ∃ z ∈ F.W \ M, G.Adj y z := by
  by_contra! none
  obtain ⟨yv,yu,_⟩ := F.memW.mp yw
  obtain ⟨m,center⟩ : ∃ m, ∀ z, (z = C.u ∨ z = C.v) → G.Adj y z → z = m := by
    rcases C.part y with ha|hb
    · refine ⟨C.u,?_⟩
      rintro z (rfl|rfl) e
      · rfl
      exact ((C.side _).mp ha (C.memB.mpr e)).elim
    refine ⟨C.v,?_⟩
    rintro z (rfl|rfl) e
    · exact ((C.other _).mp hb (C.memA.mpr e)).elim
    rfl
  have sub : G.neighborFinset y ⊆ insert x (insert m (insert T.r (insert T.s (M.erase y)))) := by
    intro z hz
    have e := (G.mem_neighborFinset _ _).mp hz
    simp only [mem_insert,mem_erase]
    by_cases zd : z ∈ F.D
    · by_cases zr : z = T.r
      · exact .inr (.inr (.inl zr))
      by_cases zs : z = T.s
      · exact .inr (.inr (.inr (.inl zs)))
      have zl : z ≠ C.l := fun h => yv ((C.leaf y).mp (h ▸ e.symm))
      have zu := T.memU.mpr ⟨zs,zr,zl,zd⟩
      exact .inl (Q.sparse bad zu hx yu e.symm xy)
    by_cases zc : z = C.u ∨ z = C.v
    · exact .inr (.inl (center z zc e))
    have zw := F.memW.mpr ⟨fun h => zc (.inr h),fun h => zc (.inl h),zd⟩
    have zm : z ∈ M := by
      by_contra n
      exact none _ (mem_sdiff.mpr ⟨zw,n⟩) e
    exact .inr (.inr (.inr (.inr ⟨e.ne.symm,zm⟩)))
  have le := card_le_card sub
  rw [card_neighborFinset_eq_degree,(mem_filter.mp yh).2] at le
  have a := card_insert_le T.s (M.erase y)
  have b := card_insert_le T.r (insert T.s (M.erase y))
  have c := card_insert_le m (insert T.r (insert T.s (M.erase y)))
  have d := card_insert_le x (insert m (insert T.r (insert T.s (M.erase y))))
  have := T.cardU
  have := C.large
  rw [card_erase_of_mem ym] at a
  omega

theorem bonus (bad : G.maxDegree ≤ G.kDominationNumber 2)
    {M : Finset α} (sub : M ⊆ F.W) (size : M.card = T.U.card)
    (peak : ∀ y ∈ M, y ∈ maxLayer G ∧ ∃ x ∈ T.U, G.Adj x y) :
    ∃ e ∈ F.W \ M, 2 ≤ (M.filter (G.Adj e)).card := by
  have su := T.cardU
  have sw := T.cardW
  have sd : (F.W \ M).card = 2 := by rw [card_sdiff_of_subset sub];omega
  obtain ⟨a,b,_,eq⟩ := card_eq_two.mp sd
  have ma : a ∈ F.W \ M := by rw [eq];simp
  have mb : b ∈ F.W \ M := by rw [eq];simp
  by_contra! none
  have cover : M ⊆ M.filter (G.Adj a) ∪ M.filter (G.Adj b) := by
    intro y hy
    obtain ⟨yh,x,hx,xy⟩ := peak y hy
    obtain ⟨z,hz,e⟩ := Q.spare bad size (sub hy) hy yh hx xy
    rw [eq,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,e.symm⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hy,e.symm⟩)
  have c := (card_le_card cover).trans (card_union_le _ _)
  have := C.large
  have := none _ ma
  have := none _ mb
  omega

theorem fix_v (bad : G.maxDegree ≤ G.kDominationNumber 2) : False := by
  obtain ⟨M,sub,size,peak,cover⟩ := Q.image bad
  obtain ⟨e,he,good⟩ := Q.bonus bad sub size peak
  let S := insert C.u (insert C.l (F.W.erase e))
  have sz : S.card < G.maxDegree := by
    have a := card_insert_le C.l (F.W.erase e)
    have b := card_insert_le C.u (insert C.l (F.W.erase e))
    rw [card_erase_of_mem (mem_sdiff.mp he).1] at a
    have := T.cardW
    have := C.large
    unfold S
    omega
  have uk : C.u ∈ S := mem_insert_self _ _
  have lk : C.l ∈ S := mem_insert_of_mem (mem_insert_self _ _)
  have live {y : α} (hy : y ∈ F.W) (ne : y ≠ e) : y ∈ S :=
    mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨ne,hy⟩))
  have inc : M ⊆ S := by
    intro y hy
    exact live (sub hy) (fun h => (mem_sdiff.mp he).2 (h ▸ hy))
  refine (not_lt_of_ge bad) (via sz ?_)
  intro x out
  have xu : x ≠ C.u := fun h => out (h ▸ uk)
  have xl : x ≠ C.l := fun h => out (h ▸ lk)
  by_cases xv : x = C.v
  · subst x; exact double uk lk C.vu (C.memB.mp C.lB).symm C.lu.symm
  by_cases xe : x = e
  · subst x
    exact good.trans (card_le_card (filter_subset_filter _ inc))
  have xd : x ∈ F.D := by
    by_contra n
    exact out (live (F.memW.mpr ⟨xv,xu,n⟩) xe)
  have xa := (C.side _).mpr (fun h => xl (F.sole Q.weak xd h))
  have ex : ∃ y ∈ M, G.Adj x y := by
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (M.filter (G.Adj e)).card by omega)
    have ym := (mem_filter.mp hy).1
    have link := Q.linked (sub ym)
    by_cases xr : x = T.r
    · subst x; exact ⟨_,ym,link.1.symm⟩
    by_cases xs : x = T.s
    · subst x; exact ⟨_,ym,link.2.symm⟩
    exact cover _ (T.memU.mpr ⟨xs,xr,xl,xd⟩)
  obtain ⟨y,hy,xy⟩ := ex
  exact double uk (inc hy) (C.memA.mp xa) xy (F.memW.mp (sub hy)).2.1.symm

end Axis.Frame.Tight.Corner

namespace Axis
variable (C : Axis G)
include C in
theorem critical : G.kDominationNumber 2 < G.maxDegree := by
  by_contra! bad
  obtain ⟨F⟩ := C.frame
  obtain ⟨T⟩ := F.force_tight bad
  rcases T.endpoints bad with left|right
  · exact T.fix_u bad left
  exact (T.corner bad right).fix_v bad

end Axis
#print axioms Axis.Frame.Tight.Corner.spare
#print axioms Axis.Frame.Tight.Corner.bonus
#print axioms Axis.Frame.Tight.Corner.fix_v
#print axioms Axis.critical
end Global402
