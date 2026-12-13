module
public import SRows

@[expose] public section
namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


lemma path_out (u : Fin B.n) (i : Fin B.L) :
    fwd (B := B) (.inl (u,i)) = if i.val + 1 < B.L then 1 else 0 := by
  rw [fwd,row_iff _ (fun _ _ => next_unique)]
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨(⟨v,k⟩|⟨v,k⟩),ht,hp⟩
    · simp only [step,pos] at hp
      omega
    · simp [tag] at ht
  · exact fun h => ⟨.inl (u,⟨_,h⟩),rfl,rfl⟩

lemma ring_out (u : Fin B.t) (i : Fin B.H) :
    fwd (B := B) (.inr (u,i)) = 1 := by
  rw [fwd,row_iff _ (fun _ _ => next_unique)]
  refine ite_eq_left_iff.mpr (fun hn => False.elim (hn ?_))
  have hp : step (B := B) (.inr (u,i)) < B.H := by
    simp only [step,H]; split <;> omega
  exact ⟨.inr (u,⟨_,hp⟩),rfl,rfl⟩

lemma forward (B : Board) : ∑ x : B.Place, fwd x =
    B.n*(6*B.K+1) + B.t*B.H := by
  have hp : (∑ i : Fin B.L, if i.val+1 < B.L then 1 else 0 : ℕ) = 6*B.K+1 := by
    let z : Fin B.L := ⟨6*B.K+1,by unfold L;omega⟩
    rw [sum_boole,Nat.cast_id]
    have ht : (univ.filter fun i : Fin B.L => i.val + 1 < B.L) = univ.erase z := by
      ext i
      simp [Fin.ext_iff,z,L]
      omega
    rw [ht,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    unfold L
    omega
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [path_out,hp,ring_out]
  simp

lemma crossed (B : Board) : ∑ x : B.Place, cross x = B.m+B.t := by
  have hc (x : B.Place) : cross x = if x ∈ univ.image (@start B) then 1 else 0 := by
    rw [cross,row_iff _ (fun a b ha hb => link_unique _ _ _ (Or.inl ha) (Or.inl hb))]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨y,d,h,_⟩
      exact mem_image.mpr ⟨d,mem_univ _,h⟩
    · intro hx
      obtain ⟨d,_,hd⟩ := mem_image.mp hx
      exact ⟨_,d,hd,rfl⟩
  simp_rw [hc]
  rw [sum_boole,Nat.cast_id]
  have hh : univ.filter (fun x => x ∈ univ.image (@start B)) = univ.image (@start B) := by
    ext
    simp
  rw [hh,card_image_of_injective _ (start_inj _),card_univ]
  simp [Link]

lemma card_order (B : Board) : Fintype.card B.Place = B.order := by
  simp [Place,order]

lemma card_size (B : Board) : B.core.edgeFinset.card = B.size := by
  have h₁ : (∑ x : B.Place, back x) = ∑ x : B.Place, fwd x := by
    unfold back fwd
    rw [sum_comm]
  have h₂ : (∑ x : B.Place, revcross x) = ∑ x : B.Place, cross x := by
    unfold revcross cross
    rw [sum_comm]
  have he := B.core.sum_degrees_eq_twice_card_edges
  simp only [partition_at,sum_add_distrib,h₁,h₂,forward,crossed] at he
  unfold size
  rw [Nat.mul_add B.t B.H,Nat.mul_one]
  omega

end SG
