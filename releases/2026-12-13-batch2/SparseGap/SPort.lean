module
public import SSegment

@[expose] public section
namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


variable {S : Finset B.Place} {x y : B.Place}

def native (x : B.Place) (e : Fin B.m) : Prop :=
  (pos x = 6*(B.R*e.val)+4 ∧ tag x = .inl (B.u e)) ∨
  (pos x = 6*(B.R*e.val)+1 ∧ tag x = .inl (B.v e))

lemma native_port (h : ¬ ∃ j : Fin B.t, ∃ x ∈ S, tag x = .inr j)
    (hx : x ∈ S) (ho : outwards S x) : ∃ e : Fin B.m, native x e := by
  obtain ⟨y,hy,g⟩ := ho
  rcases g with ⟨d,rfl,rfl⟩|⟨d,rfl,rfl⟩
  · cases d with
    | inl e => exact ⟨e,.inl ⟨rfl,rfl⟩⟩
    | inr j => exact (h ⟨j,_,hy,rfl⟩).elim
  · cases d with
    | inl e => exact ⟨e,.inr ⟨rfl,rfl⟩⟩
    | inr j => exact (h ⟨j,_,hx,rfl⟩).elim

lemma native_range {e : Fin B.m} (h : native x e) :
    6*(B.R*e.val)+1 ≤ pos x ∧ pos x ≤ 6*(B.R*e.val)+4 := by
  rcases h with ⟨h,_⟩|⟨h,_⟩ <;> omega

lemma far_ports {e f : Fin B.m} (he : native x e) (hf : native y f)
    (ht : tag x = tag y) (hp : pos x < pos y) :
    pos x+(6*B.R-3) ≤ pos y := by
  have hne : e ≠ f := by
    rintro rfl
    rcases he with ⟨he,he'⟩|⟨he,he'⟩ <;> rcases hf with ⟨hf,hf'⟩|⟨hf,hf'⟩
    · omega
    · omega
    · rw [he',hf'] at ht
      exact B.ne _ (Sum.inl.inj ht.symm)
    · omega
  obtain ⟨a,b⟩ := native_range he
  obtain ⟨c,d⟩ := native_range hf
  have h₀ := B.stride
  rcases (ne_iff_lt_or_gt.mp hne) with h|h
  · have hh := Nat.mul_le_mul_left B.R (show e.val+1 ≤ f.val from h)
    rw [Nat.mul_succ] at hh
    omega
  · have hh := Nat.mul_le_mul_left B.R (show f.val+1 ≤ e.val from h)
    rw [Nat.mul_succ] at hh
    omega

lemma no_ring (hd : thick B.core S) (hs : S.Nonempty)
    (hn : ¬ ∃ j : Fin B.t, ∃ x ∈ S, tag x = .inr j) : 6*B.R-2 ≤ S.card := by
  obtain ⟨w,hw⟩ := hs
  have hh : ∀ x ∈ S, step x = pos x+1 := by
    intro x hx
    rcases x with ⟨v,i⟩|⟨j,i⟩
    · rfl
    · exact (hn ⟨j,_,hx,rfl⟩).elim
  have h := long_run hd (tag w) ⟨w,hw,rfl⟩ pos (6*B.R-3)
    (fun x hx y _ _ h => (hh x hx).symm.trans h.2)
    (by intro x hx y hy ht hu ho hp hl
        obtain ⟨i,hi⟩ := native_port hn hx ho
        obtain ⟨j,hj⟩ := native_port hn hy hp
        exact far_ports hi hj (ht.trans hu.symm) hl)
  omega

end SG
