module
public import SLocal

@[expose] public section
namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


lemma row {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    G.degree x = ∑ y, if G.Adj x y then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree,sum_boole,Nat.cast_id]
  congr 1
  ext
  simp

lemma row_le {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p]
    (h : ∀ y z, p y → p z → y = z) :
    (∑ y, if p y then 1 else 0 : ℕ) ≤ 1 := by
  rw [sum_boole,Nat.cast_id]
  exact card_le_one.mpr fun y hy z hz => h y z (mem_filter.mp hy).2 (mem_filter.mp hz).2

lemma row_iff {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p]
    (h : ∀ y z, p y → p z → y = z) :
    (∑ y, if p y then 1 else 0 : ℕ) = if ∃ y, p y then 1 else 0 := by
  have hu := row_le p h
  rw [sum_boole,Nat.cast_id] at hu ⊢
  split
  next hx =>
    obtain ⟨x,hx⟩ := hx
    have hl : 0 < (univ.filter p).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    exact Nat.le_antisymm hu hl
  next hx =>
    rw [card_eq_zero]
    ext y
    simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
    exact fun hy => hx ⟨y,hy⟩

lemma link_unique (x y z : B.Place) (h : external x y ∨ external y x)
    (g : external x z ∨ external z x) : y = z := by
  rcases h with ⟨d,rfl,rfl⟩|⟨d,rfl,rfl⟩ <;> rcases g with ⟨e,h₁,h₂⟩|⟨e,h₁,h₂⟩
  · rw [start_inj _ h₁] at h₂; exact h₂
  · exact False.elim (start_end h₂.symm)
  · exact False.elim (start_end h₁)
  · rw [finish_inj _ h₂] at h₁; exact h₁

instance (B : Board) : DecidableRel (@internal B) := by
  intro x y; unfold internal; infer_instance

instance (B : Board) : DecidableRel (@external B) := by
  intro x y; unfold external; infer_instance

def fwd (x : B.Place) : ℕ := ∑ y, if internal x y then 1 else 0
def back (x : B.Place) : ℕ := ∑ y, if internal y x then 1 else 0
def cross (x : B.Place) : ℕ := ∑ y, if external x y then 1 else 0
def revcross (x : B.Place) : ℕ := ∑ y, if external y x then 1 else 0

lemma partition_at (x : B.Place) :
    B.core.degree x = fwd x + back x + (cross x + revcross x) := by
  rw [row,fwd,back,cross,revcross,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have h₁ := @inside_out B x y
  have h₂ := @inside_out B y x
  have h₃ := @reverse_forbidden B x y
  unfold arc at h₃
  have h₄ := @adjacent B x y
  unfold arc at h₄
  split_ifs <;> first | rfl | tauto

lemma subcubic (x : B.Place) : B.core.degree x ≤ 3 := by
  have h₁ : fwd x ≤ 1 := row_le _ (fun _ _ => next_unique)
  have h₂ : back x ≤ 1 := row_le (fun y => internal y x) (fun _ _ => prev_unique)
  have h₃ := row_le _ (link_unique x)
  have h₄ : cross x + revcross x =
      ∑ y, if external x y ∨ external y x then 1 else 0 := by
    rw [cross,revcross,← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    by_cases a : external x y
    · have b : ¬external y x := fun g => reverse_forbidden (Or.inr a) (Or.inr g)
      simp [a,b]
    · simp [a]
  rw [partition_at,h₄]
  omega

end SG
