module
public import SRows

@[expose] public section
namespace SG
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj]

omit [DecidableEq V] in
lemma tot_leaves (h : ∀ v, J.degree v ≤ 3) :
    Fintype.card (Fringe J) + 2*J.edgeFinset.card = 3*Fintype.card V := by
  rw [← J.sum_degrees_eq_twice_card_edges,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← sum_add_distrib]
  simp [Nat.sub_add_cancel (h _),Nat.mul_comm]

lemma deg_core (h : ∀ v, J.degree v ≤ 3) (x : V) :
    (complete J).degree (.inl x) = 3 := by
  rw [row,Fintype.sum_sum_type,Fintype.sum_sigma]
  have hl : (∑ y : V, if (complete J).Adj (.inl x) (.inl y) then 1 else 0 : ℕ) =
      J.degree x := by rw [row]; rfl
  rw [hl]
  have hs : (∑ v : V, ∑ i : Fin (3-J.degree v),
      if (complete J).Adj (.inl x) (.inr ⟨v,i⟩) then 1 else 0 : ℕ) = 3-J.degree x := by
    rw [sum_eq_single x]
    · simp [complete,tied]
    · intro v _ hv
      simp [complete,tied,Ne.symm hv]
    · simp
  rw [hs]
  exact Nat.add_sub_of_le (h _)

lemma deg_tip (x : Fringe J) : (complete J).degree (.inr x) = 1 := by
  rw [row,Fintype.sum_sum_type]
  simp [complete,tied]
  rw [sum_eq_single x.1]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

lemma cubes (h : ∀ v, J.degree v ≤ 3) (x : Full J) :
    (complete J).degree x = 1 ∨ (complete J).degree x = 3 := by
  cases x with
  | inl x => exact Or.inr (deg_core h x)
  | inr x => exact Or.inl (deg_tip x)

lemma m_complete (h : ∀ v, J.degree v ≤ 3) :
    (complete J).edgeFinset.card = Fintype.card (Fringe J) + J.edgeFinset.card := by
  have hh := (complete J).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hh
  simp only [deg_core h,deg_tip,sum_const,card_univ,smul_eq_mul,mul_one] at hh
  have hl := tot_leaves h
  rw [Nat.mul_comm (Fintype.card V) 3] at hh
  omega

lemma light (h : ∀ v, J.degree v ≤ 3) :
    (univ.filter fun x => (complete J).degree x = 1).card = Fintype.card (Fringe J) := by
  symm
  have hh := sum_boole (R:=ℕ) (fun v => (complete J).degree v = 1) univ
  rw [Nat.cast_id,Fintype.sum_sum_type] at hh
  rw [← hh]
  simp [deg_core h,deg_tip]

lemma heavy (h : ∀ v, J.degree v ≤ 3) :
    (univ.filter fun x => (complete J).degree x = 3).card = Fintype.card V := by
  symm
  have hh := sum_boole (R:=ℕ) (fun v => (complete J).degree v = 3) univ
  rw [Nat.cast_id,Fintype.sum_sum_type] at hh
  rw [← hh]
  simp [deg_core h,deg_tip]

end SG
