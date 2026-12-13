module
public import SRows

@[expose] public section
namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


def thick {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, G.Adj x y ∧ G.Adj x z ∧ y ≠ z

def outwards (S : Finset B.Place) (x : B.Place) : Prop :=
  ∃ y ∈ S, external x y ∨ external y x

variable {S : Finset B.Place} {x y : B.Place}

lemma parts (h : B.core.Adj x y) :
    (internal x y ∨ internal y x) ∨ (external x y ∨ external y x) := by
  have := adjacent.mp h
  unfold arc at this
  tauto

lemma one_in (h : thick B.core S) (hx : x ∈ S) :
    ∃ y ∈ S, internal x y ∨ internal y x := by
  obtain ⟨v,hv,w,hw,e,f,ne⟩ := h _ hx
  rcases parts e with a|a
  · exact ⟨_,hv,a⟩
  rcases parts f with b|b
  · exact ⟨_,hw,b⟩
  exact (ne (link_unique _ _ _ a b)).elim

lemma two_in (h : thick B.core S) (hx : x ∈ S) (ho : ¬outwards S x) :
    (∃ y ∈ S, internal y x) ∧ (∃ z ∈ S, internal x z) := by
  obtain ⟨v,hv,w,hw,e,f,ne⟩ := h _ hx
  have he := (parts e).resolve_right fun a => ho ⟨v,hv,a⟩
  have hf := (parts f).resolve_right fun a => ho ⟨w,hw,a⟩
  rcases he with a|a <;> rcases hf with b|b
  · exact (ne (next_unique a b)).elim
  · exact ⟨⟨w,hw,b⟩,⟨v,hv,a⟩⟩
  · exact ⟨⟨v,hv,a⟩,⟨w,hw,b⟩⟩
  · exact (ne (prev_unique a b)).elim

lemma long_run (h : thick B.core S) (w : Fin B.n ⊕ Fin B.t)
    (hn : ∃ x ∈ S, tag x = w) (F : B.Place → ℕ) (d : ℕ)
    (hl : ∀ x ∈ S, ∀ y ∈ S, tag x = w → internal x y → F x+1 = F y)
    (hf : ∀ x ∈ S, ∀ y ∈ S, tag x = w → tag y = w →
      outwards S x → outwards S y → F x < F y → F x+d ≤ F y) :
    d+1 ≤ S.card := by
  let T := S.filter fun x => tag x = w
  obtain ⟨v,hv,hw⟩ := hn
  have ht : T.Nonempty := ⟨v,mem_filter.mpr ⟨hv,hw⟩⟩
  obtain ⟨x,hx,hm⟩ := exists_min_image T F ht
  obtain ⟨hs,he⟩ := mem_filter.mp hx
  have hprev (y : B.Place) (hy : y ∈ S) (hi : internal y x) : False := by
    have he' := hi.1.trans he
    have h₁ := hm _ (mem_filter.mpr ⟨hy,he'⟩)
    have h₂ := hl y hy x hs he' hi
    omega
  have ho : outwards S x := by
    by_contra ha
    obtain ⟨y,hy,hi⟩ := (two_in h hs ha).1
    exact hprev _ hy hi
  have hwit (i : ℕ) (hi : i ≤ d) : ∃ y ∈ T, F y = F x+i := by
    induction i with
    | zero => exact ⟨_,hx,rfl⟩
    | succ i ih =>
      obtain ⟨y,hy,hp⟩ := ih (by omega)
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      have hnext : ∃ z ∈ S, internal y z := by
        by_cases hi0 : i = 0
        · subst i
          obtain ⟨z,hz,hz'⟩ := one_in h hy
          rcases hz' with hz'|hz'
          · exact ⟨z,hz,hz'⟩
          have he' := hz'.1.trans hy'
          have h₁ := hm _ (mem_filter.mpr ⟨hz,he'⟩)
          have h₂ := hl z hz y hy he' hz'
          omega
        · have ha : ¬outwards S y := by
            intro hb
            have := hf x hs y hy he hy' ho hb (by omega)
            omega
          exact (two_in h hy ha).2
      obtain ⟨z,hz,hi'⟩ := hnext
      refine ⟨z,mem_filter.mpr ⟨hz,hi'.1.symm.trans hy'⟩,?_⟩
      have := hl y hy z hz hy' hi'
      omega
  have hsub : (range (d+1)).image (fun i => F x+i) ⊆ S.image F := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,he'⟩ := hwit i (Nat.le_of_lt_succ (mem_range.mp hi))
    exact mem_image.mpr ⟨y,(mem_filter.mp hy).1,he'⟩
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e),card_range] at hc
  exact hc

end SG
