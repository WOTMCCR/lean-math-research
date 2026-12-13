module
public import Spines

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
  {U S : Finset V} {v : V}

lemma tree_single (hn : ∀ C : Ring G, ¬C.verts ⊆ U) (hs : Joined G S) (hsub : S ⊆ U)
    (hv : v ∈ U) (hnv : v ∉ S) (ha : Sees G S v) : inside G S v = 1 := by
  obtain ⟨x,hx,hvx⟩ := ha
  have hp : 0 < inside G S v := card_pos.mpr ⟨_,mem_filter.mpr ⟨hx,hvx⟩⟩
  by_contra hne
  have hbig : 1 < (S.filter (G.Adj v)).card := by change 1 < inside G S v;omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hbig
  obtain ⟨P⟩ := hs.spine (mem_filter.mp ha).1 (mem_filter.mp hb).1
  exact hn _ (Subset.trans (P.close_sub hab hnv (mem_filter.mp hb).2.symm
    (mem_filter.mp ha).2) (insert_subset hv hsub))

lemma tree_arcs (hu : Joined G U) (hn : ∀ C : Ring G, ¬C.verts ⊆ U) :
    arcs G U + 2 = 2*U.card := by
  classical
  let T := U.powerset.filter (fun S => Joined G S ∧ arcs G S + 2 = 2*S.card)
  obtain ⟨x,hx⟩ := hu.1
  have hne : T.Nonempty := by
    refine ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),
      joined_singleton _ _,?_⟩⟩
    simp [arcs,inside_sum]
  obtain ⟨S,hS,hmax⟩ := exists_max_image T Finset.card hne
  obtain ⟨hsub,hs,he⟩ := mem_filter.mp hS
  have ht := mem_powerset.mp hsub
  by_cases heq : U ⊆ S
  · rwa [Subset.antisymm heq ht]
  obtain ⟨a,ha,b,hb,hnb,hab⟩ := hu.2 S ht hs.1 (not_subset.mp heq)
  have hse : Sees G S b := ⟨a,ha,hab.symm⟩
  have hd := tree_single hn hs ht hb hnb hse
  have hbig : insert b S ∈ T := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hb ht),
      hs.insert_vertex hnb hse,?_⟩
    rw [arcs_insert _ hnb,hd,card_insert_of_notMem hnb]
    omega
  have hm := hmax _ hbig
  rw [card_insert_of_notMem hnb] at hm
  omega

lemma tight_iff (hu : Joined G U) (hn : ∀ C : Ring G, ¬C.verts ⊆ U) :
    TightTree G U ↔ Strict G U := by
  have ht := tree_arcs hu hn
  constructor
  · intro h D hD
    have := h.2.2 D hD
    unfold budget
    omega
  · intro h
    refine ⟨hu,hn,?_⟩
    intro D hD
    have := h D hD
    unfold budget at this
    omega

end Equality
