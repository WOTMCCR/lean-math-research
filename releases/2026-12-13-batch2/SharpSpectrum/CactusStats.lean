module
public import MarkedStats

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
  {U P : Finset V} {x y z : V} {C : Ring G}

def normalTips (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Prop :=
  ∀ x ∈ U, inside G U x = 1 → ∀ y ∈ U, G.Adj x y →
    inside G U y = 2 ∧ ∀ z ∈ U, inside G U z = 1 → G.Adj z y → z = x

lemma normal_of_code (hu : Joined G U) (hn : 2 < U.card) (h : LeafCode G U P) :
    normalTips G U := by
  intro x hx hx1 y hy hxy
  have hxp := h.2.2.1 _ hx hx1
  have hyp : y ∈ P := by
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (P.filter (G.Adj x)).card by
      rw [h.2.1 _ hx];decide)
    obtain ⟨hw,hwx⟩ := mem_filter.mp hw
    rwa [one_at hx1 hy (h.1 hw) hxy hwx]
  constructor
  · have hp := inside_pos (show Sees G U y from ⟨x,hx,hxy.symm⟩)
    have h₂ : inside G U y ≤ 2 := h.2.2.2 _ hyp
    have h₁ : inside G U y ≠ 1 := no_leaf_pair hu hn hx hy hxy hx1
    omega
  · intro z hz hz1 hzy
    exact one_at (h.2.1 _ hy) (h.2.2.1 _ hz hz1) hxp hzy.symm hxy.symm

namespace Ring

lemma outside_leaf (hsub : C.verts ⊆ U) (hx : x ∈ U) (hl : inside G U x = 1) :
    x ∈ U \ C.verts := by
  refine mem_sdiff.mpr ⟨hx,?_⟩
  intro h
  obtain ⟨i,hi,rfl⟩ := C.from_mem h
  have := C.inside_lower hsub hi
  omega

lemma outside_degree (ht : C.terminal U) (hx : x ∈ U \ C.verts) :
    inside G (C.prune U) x = inside G U x :=
  inside_restrict (prune_sub ht.1) (fun _ hy ha => mem_insert_of_mem (prune_out ht hx hy ha))

lemma root_two (ht : C.terminal U) (h : normalTips G (C.prune U)) :
    inside G (C.prune U) (C.vertex 0) = 2 :=
  (h _ (C.leaf _) (degree_leaf ht) _ (C.retained _) C.first_edge.symm).1

lemma normal_expand (ht : C.terminal U) (h : normalTips G (C.prune U)) :
    normalTips G U := by
  intro x hx hx1 y hy hxy
  have hxo := outside_leaf ht.1 hx hx1
  have hxp := C.kept hxo
  have hxl := (outside_degree ht hxo).trans hx1
  have hyo : y ∈ U \ C.verts := by
    rcases mem_insert.mp (prune_out ht hxo hy hxy) with he|he
    · subst y
      have he := (h _ hxp hxl _ (C.retained U) hxy).2 _ (C.leaf _) (degree_leaf ht)
        C.first_edge.symm
      exact ((mem_sdiff.mp hxo).2 (he ▸ C.one_in)).elim
    · exact he
  obtain ⟨hk,hn⟩ := h _ hxp hxl _ (C.kept hyo) hxy
  refine ⟨(outside_degree ht hyo).symm.trans hk,?_⟩
  intro z hz hz1 hzy
  have hzo := outside_leaf ht.1 hz hz1
  exact hn _ (C.kept hzo) ((outside_degree ht hzo).trans hz1) hzy

lemma leafCount_prune (hG : SeparatedCycles G) (ht : C.terminal U) :
    leafCount G (C.prune U) = leafCount G U + 1 := by
  let L := U.filter (fun x => inside G U x = 1)
  have he : (C.prune U).filter (fun x => inside G (C.prune U) x = 1) =
      insert (C.vertex 1) L := by
    ext x
    simp only [L,mem_filter,mem_insert]
    constructor
    · rintro ⟨hx,hl⟩
      rcases mem_insert.mp hx with h|h
      · exact .inl h
      rcases mem_insert.mp h with h|h
      · subst x
        have := (degree_root hG ht).2
        omega
      · exact .inr ⟨(mem_sdiff.mp h).1,(outside_degree ht h).symm.trans hl⟩
    · rintro (rfl|⟨hx,hl⟩)
      · exact ⟨C.leaf _,degree_leaf ht⟩
      have ho := outside_leaf ht.1 hx hl
      exact ⟨C.kept ho,(outside_degree ht ho).trans hl⟩
  have hn : C.vertex 1 ∉ L := by
    intro h
    exact (mem_sdiff.mp (outside_leaf ht.1 (mem_filter.mp h).1 (mem_filter.mp h).2)).2 C.one_in
  exact (congrArg Finset.card he).trans (card_insert_of_notMem hn)

lemma threes_expand (hG : SeparatedCycles G) (ht : C.terminal U)
    (h : normalTips G (C.prune U)) :
    ((C.prune U).filter (fun x => inside G (C.prune U) x = 3)).card + 1 ≤
    (U.filter (fun x => inside G U x = 3)).card := by
  have h₀ := root_two ht h
  have h₁ := degree_leaf ht
  have hr := (degree_root hG ht).1
  let T := (C.prune U).filter (fun x => inside G (C.prune U) x = 3)
  have hns : C.vertex 0 ∉ T := fun hh => by have := (mem_filter.mp hh).2;omega
  have hs : insert (C.vertex 0) T ⊆ U.filter (fun x => inside G U x = 3) := by
    intro x hx
    rcases mem_insert.mp hx with he|hh
    · subst x;exact mem_filter.mpr ⟨ht.1 C.zero_in,by omega⟩
    obtain ⟨hx,hx3⟩ := mem_filter.mp hh
    rcases mem_insert.mp hx with he|ho
    · subst x;omega
    rcases mem_insert.mp ho with he|ho
    · subst x;omega
    exact mem_filter.mpr ⟨(mem_sdiff.mp ho).1,(outside_degree ht ho).symm.trans hx3⟩
  exact (card_insert_of_notMem hns).symm.le.trans (card_le_card hs)

end Ring

lemma regular_tips (hu : CactusForm G U) (hn : 2 < U.card) : normalTips G U := by
  induction hu with
  | tree hj _ P hp => exact normal_of_code hj hn hp
  | cycle C he _ =>
    rw [← he]
    intro x hx hx1
    exact ((mem_sdiff.mp (C.outside_leaf (Subset.refl _) hx hx1)).2 hx).elim
  | attach C ht _ _ ih => exact Ring.normal_expand ht (ih (Ring.prune_three ht))

end Equality
