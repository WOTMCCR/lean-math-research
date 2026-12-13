import Square402
import Mathlib.Data.Fintype.Option

/-! Exact parameters of the no-leaf construction, and tighter integer bounds. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
namespace Square402
open Finset SimpleGraph Upper402 V
variable {r k l : ℕ} (f : Fin k → Fin r) (g : Fin l → Fin r)

def totalTag : V r k l → Option (Fin r)
  | hub u => some u
  | leafPair j _ => some (g j)
  | _ => none

theorem total_exact (hr : 4 ≤ r) (hk : 1 ≤ k) (hg : Function.Surjective g) :
    (G f g).totalDominationNumber = r+1 := by
  have : Nontrivial (V r k l) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [order];omega)
  obtain ⟨D,hd,he,_⟩ := total_min (G f g) (connected f g hr)
  have all : univ ⊆ D.image (totalTag (k:=k) g) := by
    intro v _
    cases v with
    | none =>
      obtain ⟨x,hx,hxy⟩ := hd (side ⟨0,hk⟩ false)
      refine mem_image.mpr ⟨_,hx,?_⟩
      cases x <;> simp [totalTag,G,rel] at hxy ⊢
    | some u =>
      obtain ⟨j,rfl⟩ := hg u
      obtain ⟨x,hx,hxy⟩ := hd (leafPair j false)
      refine mem_image.mpr ⟨_,hx,?_⟩
      cases x <;> simp [totalTag,G,rel] at hxy ⊢
      · exact hxy
      · rw [hxy.1]
  have h := (card_le_card all).trans card_image_le
  rw [card_univ,Fintype.card_option,Fintype.card_fin,he] at h
  exact le_antisymm (Nat.sInf_le ⟨_,total_set f g hr⟩) h

def blocker (D : Finset (V r k l)) : V r k l → Option (Fin r ⊕ Fin k ⊕ Fin l)
  | peak _ => none
  | hub v => some (.inl v)
  | core i | side i false => some (.inr (.inl i))
  | side i true =>
    if side i false ∈ D then none else some (.inr (.inl i))
  | leafPair j false => if hub (g j) ∈ D then some (.inr (.inr j)) else some (.inl (g j))
  | leafPair j true => some (.inr (.inr j))

theorem extra {D : Finset (V r k l)} (hd : (G f g).IsKDominating 2 D) (hk : 1 ≤ k) :
    none ∈ D.image (blocker g D) := by
  by_cases hp : ∃ t, peak t ∈ D
  · obtain ⟨t,ht⟩ := hp
    exact mem_image.mpr ⟨_,ht,rfl⟩
  let i : Fin k := ⟨0,hk⟩
  have both (t : Bool) : side i t ∈ D := by
    by_contra hn
    have sub : D.filter ((G f g).Adj (side i t)) ⊆ {core i} := by
      intro x hx
      obtain ⟨hx,had⟩ := mem_filter.mp hx
      rw [← mem_neighborFinset,ns] at had
      rcases mem_insert.mp had with e|h
      · exact mem_singleton.mpr e
      rcases mem_insert.mp h with e|e
      · exact False.elim (hp ⟨true,e ▸ hx⟩)
      · exact False.elim (hp ⟨false,(mem_singleton.mp e) ▸ hx⟩)
    have h := (hd _ hn).trans (card_le_card sub)
    rw [card_singleton] at h
    omega
  exact mem_image.mpr ⟨_,both true,by simp [blocker,both false]⟩

theorem lower_one (hk : 1 ≤ k) (hg : Function.Surjective g) :
    r+k+l+1 ≤ (G f g).kDominationNumber 2 := by
  let costs : Set ℕ := {n | ∃ D : Finset (V r k l), (G f g).IsKDominating 2 D ∧ D.card = n}
  have hex : costs.Nonempty := ⟨_,univ,by simp [IsKDominating],rfl⟩
  obtain ⟨D,hd,he⟩ := Nat.sInf_mem hex
  have all : univ ⊆ D.image (blocker g D) := by
    rintro (_|v|i|j) _
    · exact extra f g hd hk
    · by_cases hv : hub v ∈ D
      · exact mem_image.mpr ⟨_,hv,rfl⟩
      obtain ⟨j,rfl⟩ := hg v
      have hj : leafPair j false ∈ D := by
        by_contra hn
        exact hv (missing f g hd j false hn).1
      exact mem_image.mpr ⟨_,hj,by simp [blocker,hv]⟩
    · rcases triples f g hd i with hi|⟨t,ht⟩
      · exact mem_image.mpr ⟨_,hi,rfl⟩
      by_cases h : side i false ∈ D
      · exact mem_image.mpr ⟨_,h,rfl⟩
      cases t
      · contradiction
      · exact mem_image.mpr ⟨_,ht,by simp [blocker,h]⟩
    · by_cases hj : leafPair j true ∈ D
      · exact mem_image.mpr ⟨_,hj,rfl⟩
      obtain ⟨h₁,h₂⟩ := missing f g hd j true hj
      exact mem_image.mpr ⟨_,h₂,by simp [blocker,h₁]⟩
  have h := (card_le_card all).trans card_image_le
  simp only [card_univ,Fintype.card_option,Fintype.card_sum,Fintype.card_fin] at h
  change r+k+l+1 ≤ sInf costs
  omega

theorem gamma_exact (hr : 4 ≤ r) (hk : 1 ≤ k) (hg : Function.Surjective g) :
    (G f g).kDominationNumber 2 = r+k+l+1 := by
  apply le_antisymm _ (lower_one f g hk hg)
  let C : Finset (V r k l) := univ.image core
  let L : Finset (V r k l) := univ.image (fun j => leafPair j true)
  let D := insert (peak false) (U r k l ∪ (C ∪ L))
  have hp : peak false ∈ D := mem_insert_self _ _
  have hu (u : Fin r) : hub u ∈ D :=
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ u)))
  have hc (i : Fin k) : core i ∈ D :=
    mem_insert_of_mem (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (mem_univ i))))
  have hl (j : Fin l) : leafPair j true ∈ D :=
    mem_insert_of_mem (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (mem_univ j))))
  have good : (G f g).IsKDominating 2 D := by
    intro x hx
    apply one_lt_card_iff.mpr
    cases x with
    | peak t =>
      let u : Fin r := ⟨0,by omega⟩
      let v : Fin r := ⟨1,by omega⟩
      exact ⟨_,_,mem_filter.mpr ⟨hu u,True.intro⟩,mem_filter.mpr ⟨hu v,True.intro⟩,
        fun h => by have hh := congrArg Fin.val (V.hub.inj h);exact Nat.zero_ne_one hh⟩
    | hub u => exact False.elim (hx (hu u))
    | core i => exact False.elim (hx (hc i))
    | side i t =>
      exact ⟨_,_,mem_filter.mpr ⟨hp,True.intro⟩,mem_filter.mpr ⟨hc i,rfl⟩,by simp⟩
    | leafPair j t =>
      cases t
      · exact ⟨_,_,mem_filter.mpr ⟨hu (g j),rfl⟩,
          mem_filter.mpr ⟨hl j,⟨rfl,by decide⟩⟩,by simp⟩
      · exact False.elim (hx (hl j))
  have b := ((G f g).kDominationNumber_le_of_isKDominating good).trans
    (card_insert_le _ (U r k l ∪ (C ∪ L)))
  have h₁ := card_union_le (U r k l) (C ∪ L)
  have h₂ := card_union_le C L
  have h₃ : C.card ≤ k := card_image_le.trans (by simp)
  have h₄ : L.card ≤ l := card_image_le.trans (by simp)
  rw [ucard] at h₁
  omega

theorem params (hr : 4 ≤ r) (hk : 1 ≤ k) (hg : Function.Surjective g) (hc : Capacity f g) :
    (G f g).Connected ∧ (G f g).minDegree = 2 ∧
    (I (G f g)).card = 0 ∧ (X (G f g)).card = 0 ∧
    (G f g).totalDominationNumber = r+1 ∧
    (G f g).kDominationNumber 2 = r+k+l+1 ∧
    2*Fintype.card (V r k l) + 4*rhs (G f g) =
      4*(G f g).kDominationNumber 2 + 6*r + 2*k + 8 := by
  refine ⟨connected f g hr,minimum f g hr hg,low f g hr hg,exceptional f g hr hc,
    total_exact f g hr hk hg,gamma_exact f g hr hk hg,?_⟩
  rw [order,rhs,low f g hr hg,exceptional f g hr hc,total_exact f g hr hk hg,gamma_exact f g hr hk hg]
  omega

#print axioms total_exact
#print axioms lower_one
#print axioms gamma_exact
#print axioms params
end Square402
