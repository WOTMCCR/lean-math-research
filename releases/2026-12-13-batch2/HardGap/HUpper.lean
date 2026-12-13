module
public import HLower

@[expose] public section
namespace HG
open Finset SimpleGraph

open Node

variable {P : Input} {k : ℕ}
variable {S : Finset (Fin P.n)}

def keep (S : Finset (Fin P.n)) : Node P k → Bool
  | .x u => decide (u ∈ S.image Sum.inl)
  | .a _ | .c _ => true
  | v => fringe v

def plan (P : Input) (k : ℕ) (S : Finset (Fin P.n)) : Finset (Node P k) :=
  univ.filter fun v => keep (P:=P) S v

lemma chosen {v : Node P k} : v ∈ plan P k S ↔ keep S v = true :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma two (D : Finset (Node P k)) (v u w : Node P k) (hu : u ∈ nbr v) (hw : w ∈ nbr v)
    (h : u ≠ w) (h₁ : u ∈ D) (h₂ : w ∈ D) :
    2 ≤ (D.filter ((graph P k).Adj v)).card := by
  have hs : {u,w} ⊆ D.filter ((graph P k).Adj v) := by
    intro a ha
    rw [mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl
    · exact mem_filter.mpr ⟨h₁,hu⟩
    · exact mem_filter.mpr ⟨h₂,hw⟩
  simpa [h] using card_le_card hs

lemma valid (k : ℕ) (h : hits P S) : (graph P k).IsKDominating 2 (plan P k S) := by
  intro v hv
  cases v with
  | hub =>
    exact two _ _ fst snd (by simp [nbr]) (by simp [nbr]) (by simp)
      (chosen.mpr rfl) (chosen.mpr rfl)
  | x u =>
    exact two _ _ (l u) (r u) (by simp [nbr]) (by simp [nbr]) (by simp)
      (chosen.mpr rfl) (chosen.mpr rfl)
  | y j =>
    obtain ⟨u,hu,hs⟩ := h j
    have h₁ : x (.inl u) ∈ nbr (P:=P) (k:=k) (y j) :=
      mem_insert_of_mem (mem_image.mpr ⟨_,mem_image.mpr ⟨u,hu,rfl⟩,rfl⟩)
    have h₂ : x (.inl u) ∈ plan P k S := by
      rw [chosen,keep,decide_eq_true_eq]
      exact mem_image.mpr ⟨u,hs,rfl⟩
    exact two _ _ (leaf j) _ (by simp [nbr]) h₁ (by simp) (chosen.mpr rfl) h₂
  | p i | b i =>
    exact two _ _ (a i) (c i) (by simp [nbr]) (by simp [nbr]) (by simp)
      (chosen.mpr rfl) (chosen.mpr rfl)
  | _ => exact (hv (chosen.mpr rfl)).elim

lemma cost (k : ℕ) (h : hits P S) : (plan P k S).card = tips P k + 2*tiles P + S.card := by
  have hm : marked (plan P k S) = S.image Sum.inl := by
    ext v
    simp only [marked,mem_filter,mem_univ,true_and,chosen,keep,decide_eq_true_eq]
  have hy : paid (plan P k S) = ∅ := by
    ext j
    simp [paid,chosen,keep,fringe]
  have ho : unit (plan P k S) hub = 0 := by simp [unit,chosen,keep,fringe]
  have ht (i : Fin (tiles P)) : load (plan P k S) i = 2 := by
    simp [load,unit,chosen,keep,fringe]
  rw [apart _ (valid k h),hm,hy,ho,card_image_of_injective _ Sum.inl_injective,
    sum_const_nat (m:=2) (fun i _ => ht i),card_univ,Fintype.card_fin,card_empty]
  omega

lemma exact_g (P : Input) (k : ℕ) :
    (graph P k).kDominationNumber 2 = tips P k + 2*tiles P + tau P := by
  obtain ⟨S,hS,hs⟩ := optimum P
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨plan P k S,valid k hS,by rw [cost k hS,hs]⟩
  · obtain ⟨D,hD,hd⟩ := dom_opt P k
    rw [← hd]
    exact lower hD

end HG
