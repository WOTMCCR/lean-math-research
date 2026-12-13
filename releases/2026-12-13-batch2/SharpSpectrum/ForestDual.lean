module
public import TreeEnd
public import RootGrowth

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
  {U S T P : Finset V} {x y : V}

lemma forest_sparse (hn : ∀ C : Ring G, ¬C.verts ⊆ U)
    (hs : S ⊆ U) (hne : S.Nonempty) : ∃ x ∈ S, inside G S x ≤ 1 := by
  classical
  let F := S.powerset.filter (fun R => Joined G R)
  obtain ⟨z,hz⟩ := hne
  have hF : F.Nonempty := ⟨{z},mem_filter.mpr
    ⟨mem_powerset.mpr (singleton_subset_iff.mpr hz),joined_singleton _ _⟩⟩
  obtain ⟨R,hr,hm⟩ := exists_max_image F Finset.card hF
  obtain ⟨h₀,hj⟩ := mem_filter.mp hr
  have ht := mem_powerset.mp h₀
  have hd (a : V) (ha : a ∈ R) : inside G R a = inside G S a := by
    apply inside_restrict ht
    intro b hb hab
    by_contra hnb
    have hl := hm (insert b R) (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hb ht),
      hj.insert_vertex hnb ⟨_,ha,hab.symm⟩⟩)
    rw [card_insert_of_notMem hnb] at hl
    omega
  have ht' := tree_arcs hj (fun C hc => hn C (Subset.trans hc (Subset.trans ht hs)))
  by_contra! hbad
  have hg : ∑ _x ∈ R, (2:ℕ) ≤ arcs G R := by
    refine sum_le_sum ?_
    intro a ha
    rw [hd _ ha]
    exact hbad a (ht ha)
  simp only [sum_const,smul_eq_mul] at hg
  omega

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma joined_adj (hu : Joined G U) (hn : 1 < U.card) (hx : x ∈ U) : Sees G U x := by
  have hp : ∃ y ∈ U, y ∉ ({x} : Finset V) := by
    apply not_subset.mp
    intro h
    have := card_le_card h
    rw [card_singleton] at this
    omega
  obtain ⟨a,ha,y,hy,_,h⟩ := hu.2 {x} (singleton_subset_iff.mpr hx)
    (singleton_nonempty _) hp
  rw [mem_singleton.mp ha] at h
  exact ⟨y,hy,h⟩

lemma choose_target (hn : ∀ C : Ring G, ¬C.verts ⊆ U) (hs : T ⊆ U)
    (hne : T.Nonempty) (hadj : ∀ v ∈ U, Sees G U v) :
    ∃ x ∈ T, ∃ y ∈ U, G.Adj x y ∧
      ∀ z ∈ U, G.Adj x z → (∃ w ∈ T, w ≠ x ∧ G.Adj w z) → z = y := by
  let B := U.filter (fun a => 2 ≤ inside G T a)
  have hb : B ⊆ U := filter_subset _ _
  obtain ⟨x,hx,hsmall⟩ := forest_sparse hn (union_subset hs hb)
    (hne.mono (subset_union_left (s₂:=B)))
  have hxT : x ∈ T := by
    rcases mem_union.mp hx with h|h
    · exact h
    · have h₂ := (mem_filter.mp h).2
      have hm := inside_mono (G:=G) (show T ⊆ T ∪ B from subset_union_left) x
      omega
  have hek : ∀ z ∈ U, G.Adj x z → (∃ w ∈ T, w ≠ x ∧ G.Adj w z) → z ∈ B := by
    rintro z hz hxz ⟨w,hw,hne,hwz⟩
    exact mem_filter.mpr ⟨hz,inside_ge_two hw hxT hne hwz.symm hxz.symm⟩
  by_cases he : Sees G B x
  · obtain ⟨y,hy,hxy⟩ := he
    refine ⟨x,hxT,y,hb hy,hxy,?_⟩
    intro z hz hxz hz'
    by_contra hnz
    have := inside_ge_two (mem_union_right T (hek z hz hxz hz'))
      (mem_union_right T hy) hnz hxz hxy
    omega
  · obtain ⟨y,hy,hxy⟩ := hadj x (hs hxT)
    exact ⟨x,hxT,y,hy,hxy,fun z hz hxz ht => (he ⟨z,hek z hz hxz ht,hxz⟩).elim⟩

/-- A greedy primal-dual construction for the open-neighbourhood covering
problem on an arbitrary target subset of a forest without isolated vertices.
For all targets in a tree this recovers Rall's equality. -/
lemma forest_dual (hn : ∀ C : Ring G, ¬C.verts ⊆ U) (hs : T ⊆ U)
    (hadj : ∀ v ∈ U, Sees G U v) :
    ∃ D P : Finset V, D ⊆ U ∧ P ⊆ T ∧ Covers G D T ∧
      (∀ v ∈ U, inside G P v ≤ 1) ∧ D.card ≤ P.card := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases he : T.Nonempty
    · obtain ⟨x,hx,y,hy,hxy,hsw⟩ := choose_target hn hs he hadj
      let R := T.filter (fun a => ¬ G.Adj a y)
      have ht : R ⊆ T := filter_subset _ _
      have hxR : x ∉ R := fun h => (mem_filter.mp h).2 hxy
      have hlt : R ⊂ T := ⟨ht,fun hh => hxR (hh hx)⟩
      obtain ⟨D,P,hD,hP,hc,hpack,hsize⟩ := ih R hlt (Subset.trans ht hs)
      have hpx : x ∉ P := fun h => hxR (hP h)
      refine ⟨insert y D,insert x P,insert_subset hy hD,insert_subset hx (Subset.trans hP ht),
        ?_,?_,?_⟩
      · intro v hv
        by_cases h : G.Adj v y
        · exact ⟨_,mem_insert_self _ _,h⟩
        · exact sees_mono (hc v (mem_filter.mpr ⟨hv,h⟩)) (subset_insert _ _)
      · intro z hz
        rw [inside_insert _ hpx]
        split
        · next hxz =>
          have hz₀ : inside G P z = 0 := by
            by_contra hne
            have hp : 0 < (P.filter (G.Adj z)).card := Nat.pos_of_ne_zero hne
            obtain ⟨w,hw⟩ := card_pos.mp hp
            obtain ⟨hw,ha⟩ := mem_filter.mp hw
            have hwx : w ≠ x := fun e => hpx (e ▸ hw)
            have heq := hsw z hz hxz ⟨w,ht (hP hw),hwx,ha.symm⟩
            exact (mem_filter.mp (hP hw)).2 (heq ▸ ha.symm)
          omega
        · simpa using hpack z hz
      · rw [card_insert_of_notMem hpx]
        exact (card_insert_le y D).trans (Nat.add_le_add_right hsize 1)
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact ⟨∅,∅,empty_subset _,empty_subset _,by simp [Covers],by simp [inside],le_rfl⟩

end Equality
