module
public import TipGraft

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U : Finset V} {x y v w : V} {t : Bool}

namespace Fresh4

variable (F : Fresh4 U)

lemma tip_types (hx : x ∈ U) (hy : y ∈ U) (hx1 : inside G U x = 1)
    (hy2 : inside G U y = 2) (hv : v ∈ F.W) (hl : inside (F.update G x y t) F.W v = 1) :
    (v ∈ U ∧ v ≠ x ∧ inside G U v = 1) ∨ (v = F.d ∧ t = false) := by
  obtain ⟨ha,hb,hc,hd⟩ := F.new_inside hx hy G t
  rcases mem_insert.mp hv with e|h
  · subst v
    rw [hd] at hl
    exact .inr ⟨rfl,by cases t <;> simp_all⟩
  rcases mem_insert.mp h with e|h
  · subst v;omega
  rcases mem_insert.mp h with e|h
  · subst v;omega
  rcases mem_insert.mp h with e|h
  · subst v;omega
  rw [F.old_inside h] at hl
  by_cases he : v = x
  · subst v;rw [hx1,ite_eq_left rfl] at hl;omega
  by_cases he' : v = y
  · subst v;rw [hy2] at hl;omega
  exact .inl ⟨h,he,by simpa [he,he'] using hl⟩

omit [DecidableRel G.Adj] in
lemma last_edge (G : SimpleGraph V) (x y : V) (t : Bool) :
    (F.update G x y t).Adj F.d F.c :=
  (put_new (diff_fresh F.cN F.hd)).mpr (F.mem_end.mpr (.inl rfl))

lemma normal (hx : x ∈ U) (hy : y ∈ U) (hxy : G.Adj x y) (hx1 : inside G U x = 1)
    (h : normalTips G U) : normalTips (F.update G x y t) F.W := by
  have hy2 := (h _ hx hx1 _ hy hxy).1
  have hc : F.c ∈ F.W := mem_insert_of_mem F.cN
  have hnew := F.new_inside hx hy G t
  have back (z : V) (hz : z ∈ U) (hz1 : inside G U z = 1)
      (hz1' : inside (F.update G x y t) F.W z = 1) (v : V) (hv : v ∈ F.W)
      (hzv : (F.update G x y t).Adj z v) : v ∈ U ∧ G.Adj z v := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (U.filter (G.Adj z)).card from
      lt_of_lt_of_le (by decide : 0 < 1) hz1.ge)
    obtain ⟨ha,hza⟩ := mem_filter.mp ha
    have he := one_at hz1' hv (F.subW ha) hzv ((F.old_adj hz ha).mpr hza)
    exact he.symm ▸ ⟨ha,hza⟩
  intro v hv hv1 w hw hvw
  rcases F.tip_types hx hy hx1 hy2 hv hv1 with ⟨hv',hnv,hl⟩|⟨e,_⟩
  · obtain ⟨hw',ha⟩ := back _ hv' hl hv1 _ hw hvw
    obtain ⟨hw2,huniq⟩ := h _ hv' hl _ hw' ha
    have hwx : w ≠ x := by rintro rfl;omega
    have hwy : w ≠ y := by
      rintro rfl
      exact hnv (huniq _ hx hx1 hxy).symm
    refine ⟨by rw [F.old_inside hw'];simp [hw2,hwx,hwy],?_⟩
    intro z hz hz1 hzw
    rcases F.tip_types hx hy hx1 hy2 hz hz1 with ⟨hz',_,hzl⟩|⟨e,_⟩
    · exact huniq _ hz' hzl ((F.old_adj hz' hw').mp hzw)
    · subst z
      exact ((diff_fresh hw' F.cn) (one_at hz1 hw hc hzw (F.last_edge _ _ _ _))).elim
  · subst v
    have he := one_at hv1 hw hc hvw (F.last_edge _ _ _ _)
    subst w
    refine ⟨hnew.2.2.1,?_⟩
    intro z hz hz1 hzc
    rcases F.tip_types hx hy hx1 hy2 hz hz1 with ⟨hz',_,hzl⟩|⟨e,_⟩
    · exact (F.cn (back _ hz' hzl hz1 _ hc hzc).1).elim
    · exact e

end Fresh4
end Equality
