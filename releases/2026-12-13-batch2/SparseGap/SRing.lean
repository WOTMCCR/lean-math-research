module
public import SSegment
public import SScores

@[expose] public section
namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


variable {S : Finset B.Place} {j : Fin B.t}

lemma top_port (h : ∀ k : Fin B.t, (∃ x ∈ S, tag x = .inr k) → k.val ≤ j.val)
    {x : B.Place} (he : tag x = .inr j) (ho : outwards S x) : pos x = 3 := by
  obtain ⟨y,hy,g⟩ := ho
  rcases g with ⟨d,rfl,rfl⟩|⟨d,rfl,rfl⟩
  · cases d with
    | inl e => simp [tag,start] at he
    | inr k =>
      have hi := h k ⟨_,hy,rfl⟩
      rw [start] at he
      split at he
      · contradiction
      · simp only [tag,Sum.inr.injEq] at he
        have hv := congrArg Fin.val he
        simp only at hv
        omega
  · cases d with
    | inl e => simp [tag,finish] at he
    | inr k => rfl

lemma top_count (h : thick B.core S)
    (hn : ∃ x ∈ S, tag x = .inr j)
    (hm : ∀ k : Fin B.t, (∃ x ∈ S, tag x = .inr k) → k.val ≤ j.val) :
    B.H ≤ S.card := by
  by_cases ha : ∀ a : Fin B.H, hoop (B:=B) j a ∈ S
  · have hs : univ.image (hoop (B:=B) j) ⊆ S := by
      intro x hx; obtain ⟨a,_,rfl⟩ := mem_image.mp hx; exact ha a
    have hi : Function.Injective (hoop (B:=B) j) := by
      intro a b e; simpa [hoop] using e
    have := card_le_card hs
    rwa [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at this
  push Not at ha
  obtain ⟨a,ha⟩ := ha
  let F : B.Place → ℕ := fun x =>
    if pos x < a.val then pos x+B.H-a.val else pos x-a.val
  have hx {x : B.Place} (h₁ : x ∈ S) (h₂ : tag x = .inr j) :
      pos x ≠ a.val ∧ pos x < B.H ∧
        step x = (if pos x+1 = B.H then 0 else pos x+1) := by
    refine ⟨fun e => ha ((determined (y:=hoop (B:=B) j a) h₂ e) ▸ h₁),?_⟩
    rcases x with ⟨v,i⟩|⟨v,i⟩
    · simp [tag] at h₂
    · exact ⟨i.isLt,rfl⟩
  have hl (x : B.Place) (hs : x ∈ S) (y : B.Place) (ht : y ∈ S)
      (hg : tag x = .inr j) (hi : internal x y) : F x+1 = F y := by
    obtain ⟨e₁,e₂,e₃⟩ := hx hs hg
    obtain ⟨e₄,e₅,_⟩ := hx ht (hi.1.symm.trans hg)
    have e₆ := hi.2
    unfold F
    split_ifs at e₃ ⊢ <;> omega
  have hc := long_run h (.inr j) hn F B.H hl (by
    intro x _ y _ hx hy ho hp el
    unfold F at el
    rw [top_port hm hx ho,top_port hm hy hp] at el
    exact (lt_irrefl _ el).elim)
  omega

lemma any_ring (h : thick B.core S)
    (hn : ∃ j : Fin B.t, ∃ x ∈ S, tag x = .inr j) : B.H ≤ S.card := by
  classical
  let T := univ.filter fun j : Fin B.t => ∃ x ∈ S, tag x = .inr j
  obtain ⟨k,hk⟩ := hn
  have ht : T.Nonempty := ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  obtain ⟨j,hj,hm⟩ := exists_max_image T Fin.val ht
  exact top_count h (j:=j) (mem_filter.mp hj).2
    (fun l hl => hm l (mem_filter.mpr ⟨mem_univ _,hl⟩))

end SG
