module
public import WFreq
public import HWeights

@[expose] public section
namespace WG
open Finset SimpleGraph

open HG

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]


variable {P : Input}

lemma frequency (h : encodes G P) (hn : 2 ≤ n) (k : ℕ) (w : Fin P.n) :
    (atPoint (P:=P) (k:=k) (.inl w)).card = 2*n := by
  obtain ⟨pt,ix,e⟩ := h
  have he (j : Row n) :
      (Sum.inl w : Point P k) ∈ lineP P k (ix j) ↔ pt.symm w ∈ entry G j := by
    unfold lineP
    rw [e]
    constructor
    · intro h
      obtain ⟨x,hx,eq⟩ := mem_image.mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have hh := Sum.inl_injective eq
      rw [← hh,Equiv.symm_apply_apply]
      exact hi
    · intro h
      exact mem_image.mpr ⟨w,mem_image.mpr ⟨_,h,Equiv.apply_symm_apply _ _⟩,rfl⟩
  let f := fun j : Fin P.m => if
    (Sum.inl w : Point P k) ∈ lineP P k j then 1 else 0
  have ha : (atPoint (P:=P) (k:=k) (.inl w)).card = ∑ j, f j := by
    simp [atPoint,f,sum_boole]
  rw [ha,← Equiv.sum_comp ix f,← regular G hn (pt.symm w)]
  apply sum_congr rfl
  intro j _
  simp only [f,he,hit]

lemma tiles_count (h : encodes G P) : tiles P = P.n + P.m*2 + 3 := by
  rw [tiles,inc,sum_const_nat (m:=2) (fun i _ => proper h i),card_univ,Fintype.card_fin]

end WG
