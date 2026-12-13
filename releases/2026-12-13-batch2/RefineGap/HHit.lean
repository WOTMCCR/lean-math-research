module
public import HSum
public import HWeights

@[expose] public section
namespace HG
open Finset SimpleGraph

open Node

variable {P : Input} {k : ℕ}
variable {D : Finset (Node P k)}

lemma optimum (P : Input) : ∃ S, hits P S ∧ S.card = tau P := by
  have hu : hits P univ := by
    intro j
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (P.line j).card by have := P.proper j; omega)
    exact ⟨v,hv,mem_univ _⟩
  exact Nat.sInf_mem (s:={u | ∃ S, hits P S ∧ S.card = u}) ⟨_,univ,hu,rfl⟩

lemma lower_tau {S : Finset (Fin P.n)} (h : hits P S) : tau P ≤ S.card :=
  Nat.sInf_le (s:={u | ∃ S, hits P S ∧ S.card = u}) ⟨S,h,rfl⟩

lemma dom_opt (P : Input) (k : ℕ) :
    ∃ D, (graph P k).IsKDominating 2 D ∧ D.card = (graph P k).kDominationNumber 2 :=
  Nat.sInf_mem (s:={u | ∃ D, (graph P k).IsKDominating 2 D ∧ D.card = u})
    ⟨_,univ,by intro v hv; exact (hv (mem_univ v)).elim,rfl⟩

lemma lite (h : (graph P k).IsKDominating 2 D)
    {v : Node P k} (hv : fringe v = true) : v ∈ D := by
  by_contra hv'
  have hle : D.filter ((graph P k).Adj v) ⊆ (graph P k).neighborFinset v :=
    fun w hw => (mem_neighborFinset _ _ _).mpr (mem_filter.mp hw).2
  have ht := card_le_card hle
  rw [card_neighborFinset_eq_degree] at ht
  have := h v hv'
  rcases weights v with hh | hh
  · omega
  · simp [hv] at hh

def marked (D : Finset (Node P k)) : Finset (Point P k) := univ.filter fun u => x u ∈ D

def paid (D : Finset (Node P k)) : Finset (Fin P.m) := univ.filter fun j => y j ∈ D

lemma project (h : (graph P k).IsKDominating 2 D) :
    tau P ≤ (marked D).card + (paid D).card := by
  have hp (j : Fin P.m) : ∃ v, v ∈ P.line j :=
    card_pos.mp (by have := P.proper j; omega)
  choose f hf using hp
  let support := univ.filter fun u : Fin P.n => x (.inl u) ∈ D
  have hs : support.card ≤ (marked D).card := by
    let s : Finset (Point P k) := support.image Sum.inl
    have he : s.card = support.card := card_image_of_injective _ Sum.inl_injective
    rw [← he]
    apply card_le_card
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
  have ht : hits P (support ∪ (paid D).image f) := by
    intro j
    by_cases hy : y j ∈ D
    · exact ⟨f j,hf j,mem_union_right _ (mem_image.mpr
        ⟨j,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩)⟩
    by_contra! hx
    have he : D.filter ((graph P k).Adj (y j)) ⊆ {leaf j} := by
      intro w hw
      obtain ⟨hw,ha⟩ := mem_filter.mp hw
      rw [adj,nbr,mem_insert] at ha
      rcases ha with rfl | ha
      · exact mem_singleton_self _
      obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      exact (hx v hv (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hw⟩))).elim
    have hc := card_le_card he
    rw [card_singleton] at hc
    have := h (y j) hy
    omega
  refine (lower_tau ht).trans ?_
  have h₁ := card_union_le support ((paid D).image f)
  have h₂ := card_image_le (f:=f) (s:=paid D)
  omega

end HG
