import Axis402

/-! Counting the missed rows. Equality forces two vertices which cover
the entire exposed part of the larger neighbourhood. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2100000

namespace Global402
open Finset SimpleGraph Upper402 Stop402
variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
namespace Axis.Frame
variable {C : Axis G} (F : C.Frame)

theorem budget {r : α} (hr : r ∈ F.P) :
    let W := witness G C.L F.P r
    W.card + F.R.card + 2 + G.maxDegree ≤ Fintype.card α ∧
    (W.card + F.R.card + 2 + G.maxDegree = Fintype.card α →
      ∀ x ∈ C.A, x ≠ C.v → x ∉ F.R → x ≠ r → G.Adj x r) := by
  let W := witness G C.L F.P r
  have wb {x : α} (h : x ∈ W) : x ∈ C.B := (mem_erase.mp (mem_filter.mp h).1).2
  obtain ⟨m,hm,em⟩ : ∃ m, (m = C.u ∨ m = C.v) ∧ ¬ G.Adj r m := by
    rcases C.part r with ha|hb
    · exact ⟨_,.inr rfl,(C.cross _).mp (C.memA.mp ha)⟩
    · exact ⟨_,.inl rfl,fun h => (C.other _).mp hb (C.memA.mpr h)⟩
  have wr : Disjoint W F.R := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (ne_of_gt (mem_filter.mp hx).2.2.2) (mem_filter.mp hy).2.2.2.2
  have mout : m ∉ W ∪ F.R := by
    intro h
    rcases mem_union.mp h with hw|hR
    · rcases hm with hu|hv
      · exact (mem_erase.mp (mem_filter.mp hw).1).1 hu
      · exact (C.memB.mp (wb hw)).ne hv
    rcases hm with hu|hv
    · exact F.ur (hu ▸ hR)
    · exact F.vr (hv ▸ hR)
  have rn : r ∉ insert m (W ∪ F.R) := by
    intro h
    rcases mem_insert.mp h with e|h
    · rcases hm with hu|hv
      · exact F.pu (e.trans hu ▸ hr)
      · exact F.pv (e.trans hv ▸ hr)
    rcases mem_union.mp h with hw|hR
    · exact (mem_filter.mp hw).2.2.1 rfl
    exact disjoint_left.mp F.pr hr hR
  let U := insert r (insert m (W ∪ F.R))
  have un : Disjoint U (G.neighborFinset r) := by
    apply Finset.disjoint_left.mpr
    intro x hx h
    have e := (G.mem_neighborFinset _ _).mp h
    rcases mem_insert.mp hx with er|hx
    · exact e.ne er.symm
    rcases mem_insert.mp hx with hm'|hx
    · exact em (hm' ▸ e)
    rcases mem_union.mp hx with hw|hR
    · exact (mem_filter.mp hw).2.1 e.symm
    exact F.silent hR hr e.symm
  have eq : (U ∪ G.neighborFinset r).card = W.card + F.R.card + 2 + G.maxDegree := by
    rw [card_union_of_disjoint un,card_neighborFinset_eq_degree,(mem_filter.mp (F.ph hr)).2]
    unfold U
    rw [card_insert_of_notMem rn,card_insert_of_notMem mout,card_union_of_disjoint wr]
  refine ⟨eq.ge.trans (card_le_univ _),?_⟩
  intro heq x ha hv hR hxr
  have full := eq_univ_of_card _ (eq.trans heq)
  have hx : x ∈ U ∪ G.neighborFinset r := by rw [full];exact mem_univ _
  rcases mem_union.mp hx with h|h
  · rcases mem_insert.mp h with er|h
    · exact (hxr er).elim
    rcases mem_insert.mp h with em'|h
    · rcases hm with hu|hv'
      · exact ((C.memA.mp ha).ne (em'.trans hu)).elim
      · exact (hv (em'.trans hv')).elim
    rcases mem_union.mp h with hw|hr'
    · exact ((C.side _).mp ha (wb hw)).elim
    · exact (hR hr').elim
  exact ((G.mem_neighborFinset _ _).mp h).symm

structure Tight (F : C.Frame) where
  r : α
  s : α
  rp : r ∈ F.P
  sp : s ∈ F.P
  rs : r ≠ s
  size : F.D.card + 1 = G.maxDegree
  hits : ∀ x ∈ C.A, x ≠ C.v → x ∉ F.R →
    (x ≠ r → G.Adj x r) ∧ (x ≠ s → G.Adj x s)

theorem force_tight (bad : G.maxDegree ≤ G.kDominationNumber 2) : Nonempty F.Tight := by
  have cost : G.maxDegree ≤ F.D.card + 1 := le_of_not_gt fun h => (not_lt_of_ge bad) (F.loose h)
  obtain ⟨z,hz⟩ := F.pn
  obtain ⟨r,hr,_⟩ := F.rule z hz
  have b := F.budget hr.1
  have c := b.1
  have sz := F.sizeD
  have o := C.ord
  have gr := hr.2
  have size : F.D.card + 1 = G.maxDegree := by omega
  have p2 : 1 < F.P.card := by omega
  obtain ⟨s,hs,ne⟩ := F.rule r hr.1
  have rs := (ne.resolve_left (not_le.mpr p2)).symm
  have b' := F.budget hs.1
  have c' := b'.1
  have gs := hs.2
  refine ⟨r,s,hr.1,hs.1,rs,size,?_⟩
  intro x hx hv hR
  exact ⟨b.2 (by omega) _ hx hv hR,b'.2 (by omega) _ hx hv hR⟩

namespace Tight
variable {F : C.Frame} (T : F.Tight)

theorem either {x : α} (hx : x ∈ C.A) (xv : x ≠ C.v) (xr : x ∉ F.R)
    {y : α} (hy : y = T.r ∨ y = T.s) (ne : x ≠ y) : G.Adj x y := by
  rcases hy with rfl|rfl
  · exact (T.hits _ hx xv xr).1 ne
  exact (T.hits _ hx xv xr).2 ne

theorem pair {x : α} (hx : x ∈ C.A) (xv : x ≠ C.v) (xr : x ∉ F.R)
    (nr : x ≠ T.r) (ns : x ≠ T.s) {D : Finset α} (hr : T.r ∈ D) (hs : T.s ∈ D) :
    2 ≤ (D.filter (G.Adj x)).card := by
  have h := T.hits _ hx xv xr
  exact double hr hs (h.1 nr) (h.2 ns) T.rs

include T in
theorem endpoints (bad : G.maxDegree ≤ G.kDominationNumber 2) :
    (F.D.filter (G.Adj C.u)).card ≤ 1 ∨ (F.D.filter (G.Adj C.v)).card ≤ 1 := by
  by_contra! h
  have hc := T.size
  refine (not_lt_of_ge bad) (via (D:=F.D) (by omega) ?_)
  intro x out
  by_cases xu : x = C.u
  · subst x; exact h.1
  by_cases xv : x = C.v
  · subst x; exact h.2
  rcases C.part x with ha|hb
  · exact T.pair ha xv (fun e => out (F.rd e)) (fun e => out (e ▸ F.pd T.rp))
      (fun e => out (e ▸ F.pd T.sp)) (F.pd T.rp) (F.pd T.sp)
  exact (F.twice out hb xu).trans (card_le_card (filter_subset_filter _ F.pd))

end Tight
end Axis.Frame
#print axioms Axis.Frame.budget
#print axioms Axis.Frame.force_tight
#print axioms Axis.Frame.Tight.endpoints
end Global402
