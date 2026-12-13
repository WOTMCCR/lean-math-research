import Near402

/-! Exact numerical certificates for the last construction. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2300000
namespace Booster402
open Finset SimpleGraph Upper402 Square402 Square402.V
variable {r k l : ℕ} (f : Fin k → Fin r) (g : Fin l → Fin r) (i : Fin k)

def classify : W r k l → Option (Fin r)
  | none => none
  | some x => totalTag g x

theorem total_exact (hr : 5 ≤ r) (hg : Function.Surjective g) :
    (graph f g i).totalDominationNumber = r+1 := by
  have : Nontrivial (W r k l) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [order];omega)
  obtain ⟨D,hd,he,_⟩ := total_min (graph f g i) (connected f g i hr)
  have all : univ ⊆ D.image (classify (k:=k) g) := by
    intro v _
    cases v with
    | none =>
      obtain ⟨x,hx,hxy⟩ := hd (some (side i true))
      refine mem_image.mpr ⟨_,hx,?_⟩
      cases x with
      | none => rfl
      | some x => cases x <;> simp [classify,totalTag,graph,rel,Square402.G,Square402.rel] at hxy ⊢
    | some u =>
      obtain ⟨j,rfl⟩ := hg u
      obtain ⟨x,hx,hxy⟩ := hd (some (leafPair j false))
      refine mem_image.mpr ⟨_,hx,?_⟩
      cases x with
      | none => simp [graph,rel,special] at hxy
      | some x =>
        cases x <;> simp [classify,totalTag,graph,rel,Square402.G,Square402.rel] at hxy ⊢
        · exact hxy
        · rw [hxy.1]
  have h := (card_le_card all).trans card_image_le
  rw [card_univ,Fintype.card_option,Fintype.card_fin,he] at h
  exact le_antisymm (Nat.sInf_le ⟨_,total_set f g i hr⟩) h

theorem gamma_exact (hr : 5 ≤ r) (hk : 2 ≤ k) (hg : Function.Surjective g) :
    (graph f g i).kDominationNumber 2 = r+k+l+2 := by
  apply le_antisymm _ (lower f g i hr hk hg)
  let C : Finset (V r k l) := univ.image core
  let L : Finset (V r k l) := univ.image (fun j => leafPair j true)
  let D := highSet r k l ∪ ((U r k l ∪ (C ∪ L)).map up)
  have hp (b : Bool) : some (peak b) ∈ D :=
    mem_union_left _ (by cases b <;> simp [highSet])
  have hu (u : Fin r) : some (hub u) ∈ D :=
    mem_union_right _ (mem_map.mpr ⟨_,mem_union_left _ (mem_image_of_mem _ (mem_univ u)),rfl⟩)
  have hc (j : Fin k) : some (core j) ∈ D :=
    mem_union_right _ (mem_map.mpr ⟨_,mem_union_right _ (mem_union_left _ (mem_image_of_mem _
      (mem_univ j))),rfl⟩)
  have hl (j : Fin l) : some (leafPair j true) ∈ D :=
    mem_union_right _ (mem_map.mpr ⟨_,mem_union_right _ (mem_union_right _ (mem_image_of_mem _
      (mem_univ j))),rfl⟩)
  have good : (graph f g i).IsKDominating 2 D := by
    intro x hx
    apply one_lt_card_iff.mpr
    cases x with
    | none =>
      exact ⟨_,_,mem_filter.mpr ⟨hp true,by simp [graph,rel,special]⟩,
        mem_filter.mpr ⟨hp false,by simp [graph,rel,special]⟩,by simp⟩
    | some x =>
      cases x with
      | peak b => exact False.elim (hx (hp b))
      | hub u => exact False.elim (hx (hu u))
      | core j => exact False.elim (hx (hc j))
      | side j b =>
        exact ⟨_,_,mem_filter.mpr ⟨hp true,True.intro⟩,mem_filter.mpr ⟨hp false,True.intro⟩,by simp⟩
      | leafPair j b =>
        cases b
        · exact ⟨_,_,mem_filter.mpr ⟨hu (g j),rfl⟩,
            mem_filter.mpr ⟨hl j,⟨rfl,by decide⟩⟩,by simp⟩
        · exact False.elim (hx (hl j))
  have b := ((graph f g i).kDominationNumber_le_of_isKDominating good).trans
    (card_union_le (highSet r k l) ((U r k l ∪ (C ∪ L)).map up))
  have h₁ := card_union_le (U r k l) (C ∪ L)
  have h₂ := card_union_le C L
  have h₃ : C.card ≤ k := card_image_le.trans (by simp)
  have h₄ : L.card ≤ l := card_image_le.trans (by simp)
  have h₅ : (highSet r k l).card = 2 := by simp [highSet]
  rw [h₅,card_map] at b
  rw [ucard] at h₁
  omega

theorem penalty (hr : 5 ≤ r) (hk : 2 ≤ k) (hg : Function.Surjective g) (cap : Capacity f g) :
    2*Fintype.card (W r k l) + 4*rhs (graph f g i) =
      4*(graph f g i).kDominationNumber 2 + 6*r+2*k+6 := by
  rw [order,rhs,low f g i hr hg,exceptional f g i hr cap,
    total_exact f g i hr hg,gamma_exact f g i hr hk hg]
  omega

#print axioms total_exact
#print axioms gamma_exact
#print axioms penalty
end Booster402
