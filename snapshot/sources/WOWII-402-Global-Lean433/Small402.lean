import Large402

/-! The smaller hub can be repaired by a single exchange unless the
stopping set has just two members. Identify that remaining configuration. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2100000

namespace Global402
open Finset SimpleGraph Upper402 Stop402
variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
namespace Axis.Frame
variable {C : Axis G} (F : C.Frame)

def narrow := (F.D.filter (G.Adj C.v)).card ≤ 1

theorem sole (h : F.narrow) {x : α} (hx : x ∈ F.D) (hb : x ∈ C.B) : x = C.l :=
  unique h hx F.ld (C.memB.mp hb).symm (C.memB.mp C.lB).symm

theorem onA (h : F.narrow) {x : α} (hx : x ∈ F.P) : x ∈ C.A :=
  (C.side _).mpr fun e => F.pl (F.sole h (F.pd hx) e ▸ hx)

def W := ((univ \ F.D).erase C.u).erase C.v

theorem memW {x : α} : x ∈ F.W ↔ x ≠ C.v ∧ x ≠ C.u ∧ x ∉ F.D := by
  simp only [W,mem_erase,mem_sdiff,mem_univ,true_and]

namespace Tight
variable {F : C.Frame} (T : F.Tight)
def U := ((F.D.erase C.l).erase T.r).erase T.s
theorem memU {x : α} : x ∈ T.U ↔ x ≠ T.s ∧ x ≠ T.r ∧ x ≠ C.l ∧ x ∈ F.D := by
  simp only [U,mem_erase]

theorem cardU : T.U.card + 4 = G.maxDegree := by
  have rl : T.r ≠ C.l := fun h => F.pl (h ▸ T.rp)
  have sl : T.s ≠ C.l := fun h => F.pl (h ▸ T.sp)
  have rr := mem_erase.mpr ⟨rl,F.pd T.rp⟩
  have ss := mem_erase.mpr ⟨T.rs.symm,mem_erase.mpr ⟨sl,F.pd T.sp⟩⟩
  rw [U,card_erase_of_mem ss,card_erase_of_mem rr,card_erase_of_mem F.ld]
  have := T.size
  have := C.large
  omega

include T in
theorem cardW : F.W.card + 2 = G.maxDegree := by
  have u := mem_sdiff.mpr ⟨mem_univ _,F.ud⟩
  have v := mem_erase.mpr ⟨C.vu.ne,mem_sdiff.mpr ⟨mem_univ _,F.vd⟩⟩
  rw [W,card_erase_of_mem v,card_erase_of_mem u,card_sdiff_of_subset (subset_univ _),card_univ]
  have := T.size
  have := C.ord
  have := C.large
  omega

structure Corner (T : F.Tight) : Prop where
  weak : F.narrow
  two : ∀ x ∈ F.P, x = T.r ∨ x = T.s

theorem corner (bad : G.maxDegree ≤ G.kDominationNumber 2) (h : F.narrow) : T.Corner := by
  refine ⟨h,?_⟩
  intro t ht
  by_contra! n
  let S := insert C.v (F.D.erase t)
  have sz : S.card < G.maxDegree := by
    have le := card_insert_le C.v (F.D.erase t)
    rw [card_erase_of_mem (F.pd ht)] at le
    have := T.size
    have := C.large
    unfold S
    omega
  have keep {y : α} (hy : y ∈ F.P) (ne : y ≠ t) : y ∈ S :=
    mem_insert_of_mem (mem_erase.mpr ⟨ne,F.pd hy⟩)
  have rk := keep T.rp n.1.symm
  have sk := keep T.sp n.2.symm
  have vk : C.v ∈ S := mem_insert_self _ _
  refine (not_lt_of_ge bad) (via sz ?_)
  intro x out
  have xv : x ≠ C.v := fun e => out (e ▸ vk)
  have xr : x ≠ T.r := fun e => out (e ▸ rk)
  have xs : x ≠ T.s := fun e => out (e ▸ sk)
  have cold : x ∉ F.R := by
    intro e
    have xt : x ≠ t := fun ne => Finset.disjoint_left.mp F.pr ht (ne ▸ e)
    exact out (mem_insert_of_mem (mem_erase.mpr ⟨xt,F.rd e⟩))
  rcases C.part x with ha|hb
  · exact T.pair ha xv cold xr xs rk sk
  by_cases xu : x = C.u
  · subst x
    exact double vk rk C.vu.symm (C.memA.mp (F.onA h T.rp)).symm (fun e => F.pv (e ▸ T.rp))
  have xd : x ∉ F.D := by
    intro e
    have xt : x ≠ t := fun ne => (C.other _).mp hb (ne ▸ F.onA h ht)
    exact out (mem_insert_of_mem (mem_erase.mpr ⟨xt,e⟩))
  obtain ⟨y,z,hy,hz,nyz⟩ := one_lt_card_iff.mp (F.twice xd hb xu)
  have use {w : α} (hw : w ∈ F.P.filter (G.Adj x)) (wt : w ≠ t) :
      2 ≤ (S.filter (G.Adj x)).card := by
    obtain ⟨wp,xw⟩ := mem_filter.mp hw
    exact double vk (keep wp wt) (C.memB.mp hb) xw (fun e => F.pv (e ▸ wp))
  by_cases yt : y = t
  · exact use hz (fun zt => nyz (yt.trans zt.symm))
  exact use hy yt

namespace Corner
variable {T : F.Tight} (Q : T.Corner)
include Q

theorem ua {x : α} (h : x ∈ T.U) : x ∈ C.A :=
  (C.side _).mpr fun e => (T.memU.mp h).2.2.1 (F.sole Q.weak (T.memU.mp h).2.2.2 e)

theorem ur {x : α} (h : x ∈ T.U) : x ∈ F.R := by
  obtain ⟨ns,nr,_,hd⟩ := T.memU.mp h
  rcases mem_union.mp hd with hp|hr
  · exact ((Q.two _ hp).elim nr ns).elim
  exact hr

theorem rs_edge : G.Adj T.r T.s :=
  (T.hits _ (F.onA Q.weak T.rp) (fun h => F.pv (h ▸ T.rp))
    (Finset.disjoint_left.mp F.pr T.rp)).2 T.rs

theorem linked {x : α} (h : x ∈ F.W) : G.Adj x T.r ∧ G.Adj x T.s := by
  obtain ⟨xv,xu,xd⟩ := F.memW.mp h
  rcases C.part x with ha|hb
  · have k := T.hits _ ha xv (fun e => xd (F.rd e))
    exact ⟨k.1 (fun e => xd (e ▸ F.pd T.rp)),k.2 (fun e => xd (e ▸ F.pd T.sp))⟩
  obtain ⟨y,z,hy,hz,nyz⟩ := one_lt_card_iff.mp (F.twice xd hb xu)
  obtain ⟨yp,xy⟩ := mem_filter.mp hy
  obtain ⟨zp,xz⟩ := mem_filter.mp hz
  rcases Q.two _ yp with rfl|rfl <;> rcases Q.two _ zp with rfl|rfl
  · exact (nyz rfl).elim
  · exact ⟨xy,xz⟩
  · exact ⟨xz,xy⟩
  · exact (nyz rfl).elim

end Corner
end Tight
end Axis.Frame
#print axioms Axis.Frame.Tight.corner
#print axioms Axis.Frame.Tight.Corner.linked
end Global402
