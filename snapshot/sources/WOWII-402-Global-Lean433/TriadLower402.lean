import TriadCost402

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3500000
namespace Triad402
open Finset SimpleGraph Upper402 V
open Square402 (fibre)
variable {r k l : ℕ}
variable (f : Fin k → Fin r) (g : Fin l → Fin r) (p : Bool → Fin k) (w : Bool → Fin r)

variable {D : Finset (V r k l)} (hd : (G f g p w).IsKDominating 2 D)
include hd in
theorem pairs (j : Fin l) (t : Bool) (hn : leafPair j t ∉ D) :
    hub (g j) ∈ D ∧ leafPair j (!t) ∈ D := by
  have sub : D.filter ((G f g p w).Adj (leafPair j t)) ⊆
      (G f g p w).neighborFinset (leafPair j t) :=
    fun _ h => (mem_neighborFinset _ _ _).mpr (mem_filter.mp h).2
  have eq := eq_of_subset_of_card_le sub
    (by rw [card_neighborFinset_eq_degree,dl];exact hd _ hn)
  rw [nl] at eq
  have hs := filter_subset ((G f g p w).Adj (leafPair j t)) D
  rw [eq] at hs
  exact ⟨hs (mem_insert_self _ _), hs (mem_insert_of_mem (mem_singleton_self _))⟩

include hd in
theorem triples (j : Fin k) :
    core j ∈ D ∨ side j true ∈ D ∨ side j false ∈ D := by
  by_contra! bad
  have sub : D.filter ((G f g p w).Adj (core j)) ⊆ {hub (f j)} := by
    intro x hx
    obtain ⟨hx,hxy⟩ := mem_filter.mp hx
    rw [←mem_neighborFinset,nc] at hxy
    simp only [mem_insert,mem_singleton] at hxy
    rcases hxy with rfl|rfl|rfl
    · exact mem_singleton_self _
    · exact False.elim (bad.2.2 hx)
    · exact False.elim (bad.2.1 hx)
  have e := (hd _ bad.1).trans (card_le_card sub)
  rw [card_singleton] at e
  omega

def tag (u : Fin r) (D : Finset (V r k l)) : V r k l → Fin r ⊕ Fin k ⊕ Fin l
  | sky | gift _ | peak _ => .inl u
  | hub v => .inl v
  | core j | side j _ => .inr (.inl j)
  | leafPair j false => if hub (g j) ∈ D then .inr (.inr j) else .inl (g j)
  | leafPair j true => .inr (.inr j)

theorem lower (hr : 5 ≤ r) (hk : 3 ≤ k) (hp : Function.Injective p) (hg : Function.Surjective g) :
    r+k+l+3 ≤ (G f g p w).kDominationNumber 2 := by
  let costs : Set ℕ := {n | ∃ D : Finset (V r k l), (G f g p w).IsKDominating 2 D ∧ D.card = n}
  have hex : costs.Nonempty := ⟨_,univ,by simp [IsKDominating],rfl⟩
  obtain ⟨D,hD,he⟩ := Nat.sInf_mem hex
  let u : Fin r := ⟨0,by omega⟩
  let R := D \ budget D
  have mem (x : V r k l) (hx : x ∈ D) (h : ¬ spare D x) : x ∈ R :=
    mem_sdiff.mpr ⟨hx,fun e => h (mem_filter.mp e).2⟩
  have all : univ ⊆ R.image (tag g u D) := by
    rintro (v|j|b) _
    · by_cases hv : hub v ∈ D
      · exact mem_image.mpr ⟨_,mem _ hv (by simp [spare]),rfl⟩
      obtain ⟨j,rfl⟩ := hg v
      have hj : leafPair j false ∈ D := by
        by_contra hn
        exact hv (pairs f g p w hD j false hn).1
      exact mem_image.mpr ⟨_,mem _ hj (by simp [spare]),by simp [tag,hv]⟩
    · by_cases c : core j ∈ D
      · exact mem_image.mpr ⟨_,mem _ c (by simp [spare]),rfl⟩
      by_cases t : side j true ∈ D
      · exact mem_image.mpr ⟨_,mem _ t (by simp [spare]),rfl⟩
      have h := ((triples f g p w hD j).resolve_left c).resolve_left t
      exact mem_image.mpr ⟨_,mem _ h (by simp [spare,c,t]),rfl⟩
    · by_cases hb : leafPair b true ∈ D
      · exact mem_image.mpr ⟨_,mem _ hb (by simp [spare]),rfl⟩
      obtain ⟨h₁,h₂⟩ := pairs f g p w hD b true hb
      exact mem_image.mpr ⟨_,mem _ h₂ (by simp [spare]),by simp [tag,h₁]⟩
  have h := (card_le_card all).trans card_image_le
  simp only [card_univ,Fintype.card_sum,Fintype.card_fin] at h
  have hsmall : R.card + (budget D).card = D.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hh := saved f g p w hD hk hp
  change r+k+l+3 ≤ sInf costs
  omega

#print axioms lower
end Triad402
