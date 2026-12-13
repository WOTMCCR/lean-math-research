module
public import Branches

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {U : Finset V}
  {C : Ring G} {x y : V} {i : ℕ}

namespace Ring

lemma zero_in (C : Ring G) : C.vertex 0 ∈ C.verts := C.mem C.zero_lt
lemma one_in (C : Ring G) : C.vertex 1 ∈ C.verts := C.mem C.one_lt
lemma zero_out (C : Ring G) (U : Finset V) : C.vertex 0 ∉ U \ C.verts :=
  fun h => (mem_sdiff.mp h).2 C.zero_in

lemma one_out (C : Ring G) (U : Finset V) :
    C.vertex 1 ∉ insert (C.vertex 0) (U \ C.verts) := by
  intro h
  rcases mem_insert.mp h with he|he
  · exact C.first_edge.ne.symm he
  · exact (mem_sdiff.mp he).2 C.one_in

lemma retained (C : Ring G) (U : Finset V) : C.vertex 0 ∈ C.prune U :=
  mem_insert_of_mem (mem_insert_self _ _)

lemma leaf (C : Ring G) (U : Finset V) : C.vertex 1 ∈ C.prune U :=
  mem_insert_self _ _

lemma kept (C : Ring G) : U \ C.verts ⊆ C.prune U :=
  fun _ h => mem_insert_of_mem (mem_insert_of_mem h)

lemma prune_sub (hs : C.verts ⊆ U) : C.prune U ⊆ U :=
  insert_subset (hs C.one_in) (insert_subset (hs C.zero_in) sdiff_subset)

lemma prune_size (hs : C.verts ⊆ U) : (C.prune U).card + C.n = U.card+2 := by
  have he := card_le_card hs
  rw [prune,card_insert_of_notMem (C.one_out U),card_insert_of_notMem (C.zero_out U),
    card_sdiff_of_subset hs,C.card]
  rw [C.card] at he
  omega

lemma prune_out (ht : C.terminal U) (hx : x ∈ U \ C.verts) (hy : y ∈ U) (ha : G.Adj x y) :
    y ∈ insert (C.vertex 0) (U \ C.verts) := by
  by_cases hcy : y ∈ C.verts
  · obtain ⟨i,hi,rfl⟩ := C.from_mem hcy
    have he : i = 0 := by
      by_contra hne
      have hx' := mem_sdiff.mp hx
      exact ht.2.2 i hi hne ⟨_,hx'.1,hx'.2,ha.symm⟩
    exact mem_insert.mpr (.inl (congrArg C.vertex he))
  · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hy,hcy⟩)

lemma joined_prune (hu : Joined G U) (ht : C.terminal U) : Joined G (C.prune U) := by
  refine Joined.insert_vertex ?_ (C.one_out U) ⟨_,mem_insert_self _ _,C.first_edge.symm⟩
  apply joined_of_root (mem_insert_self _ _)
  intro T ht' hne hnr
  have hsub : T ⊆ U \ C.verts := by
    intro x hx
    exact (mem_insert.mp (ht' hx)).resolve_left (fun e => hnr (e ▸ hx))
  obtain ⟨x,hx,y,hy,hny,ha⟩ := hu.2 T (Subset.trans hsub sdiff_subset)
    hne ⟨_,ht.1 C.zero_in,hnr⟩
  exact ⟨x,hx,y,prune_out ht (hsub hx) hy ha,hny,ha⟩

lemma prune_three (ht : C.terminal U) : 2 < (C.prune U).card := by
  rw [prune,card_insert_of_notMem (C.one_out U),card_insert_of_notMem (C.zero_out U)]
  obtain ⟨x,hx,hnx,_⟩ := ht.2.1
  have hp : 0 < (U \ C.verts).card := card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,hnx⟩⟩
  omega

lemma leaf_only (ht : C.terminal U) (hy : y ∈ C.prune U) (ha : G.Adj (C.vertex 1) y) :
    y = C.vertex 0 := by
  rcases mem_insert.mp hy with he|he
  · exact (ha.ne he.symm).elim
  rcases mem_insert.mp he with he|he
  · exact he
  obtain ⟨hy,hny⟩ := mem_sdiff.mp he
  exact (ht.2.2 _ C.one_lt (by decide) ⟨_,hy,hny,ha⟩).elim

lemma neighbor (hG : SeparatedCycles G) (hi : i < C.n)
    (hn : ¬C.occupied U i) (hy : y ∈ U) (ha : G.Adj (C.vertex i) y) :
    y = C.vertex (left C.n i) ∨ y = C.vertex (right C.n i) := by
  obtain ⟨_,h⟩ := get_labels hG C
  have hcy : y ∈ C.verts := by
    by_contra hny
    exact hn ⟨y,hy,hny,ha⟩
  exact h.on_cycle hi hcy ha

variable [DecidableRel G.Adj]

lemma degree_two (hG : SeparatedCycles G) (hs : C.verts ⊆ U) (hi : i < C.n)
    (hn : ¬C.occupied U i) : inside G U (C.vertex i) = 2 := by
  have he : U.filter (G.Adj (C.vertex i)) =
      {C.vertex (left C.n i),C.vertex (right C.n i)} := by
    ext y
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · exact fun h => neighbor hG hi hn h.1 h.2
    · rintro (rfl|rfl)
      · exact ⟨hs (C.mem (left_lt hi)),C.prev hi⟩
      · exact ⟨hs (C.mem (right_lt hi)),C.edge _ hi⟩
  rw [inside,he,card_pair (C.ne (left_lt hi) (right_lt hi) (left_ne_right C.size hi))]

lemma degree_bare (hG : SeparatedCycles G) (hi : i < C.n) :
    inside G C.verts (C.vertex i) = 2 := by
  apply degree_two hG (Subset.refl _) hi
  rintro ⟨x,hx,hnx,_⟩
  exact hnx hx

lemma degree_leaf (ht : C.terminal U) : inside G (C.prune U) (C.vertex 1) = 1 := by
  have he : (C.prune U).filter (G.Adj (C.vertex 1)) = {C.vertex 0} := by
    ext y
    simp only [mem_filter,mem_singleton]
    exact ⟨fun h => leaf_only ht h.1 h.2,by rintro rfl;exact ⟨C.retained U,C.first_edge.symm⟩⟩
  rw [inside,he,card_singleton]

lemma degree_root (hG : SeparatedCycles G) (ht : C.terminal U) :
    inside G U (C.vertex 0) = inside G (C.prune U) (C.vertex 0)+1 ∧
    2 ≤ inside G (C.prune U) (C.vertex 0) := by
  have hs : inside G (U \ C.verts) (C.vertex 0) + inside G C.verts (C.vertex 0) =
      inside G U (C.vertex 0) := by
    rw [inside_sum,inside_sum,inside_sum,sum_sdiff ht.1]
  rw [degree_bare hG C.zero_lt] at hs
  obtain ⟨x,hx,hnx,ha⟩ := ht.2.1
  have hd : 0 < inside G (U \ C.verts) (C.vertex 0) :=
    card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,hnx⟩,ha⟩⟩
  have he : inside G (C.prune U) (C.vertex 0) =
      1 + inside G (U \ C.verts) (C.vertex 0) := by
    rw [prune,inside_insert _ (C.one_out U),inside_insert _ (C.zero_out U)]
    simp [C.first_edge.symm]
  omega

end Ring

end Equality
