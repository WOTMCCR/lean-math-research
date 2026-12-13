module
public import HSwitch

@[expose] public section
namespace HG.Mask
open Finset SimpleGraph

variable {n : ℕ} {L : Labels n} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]


def tick (v : Raw n) (T : Finset (Raw n)) : ℕ := if v ∈ T then 1 else 0

lemma tick_two (v : Raw n) {a b : Raw n} (h : a ≠ b) :
    tick v {a,b} = (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
  by_cases ha : v = a
  · subst v; simp [tick,h]
  · simp [tick,ha]

lemma toggle (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Raw n) (i j : Fin n) :
    (∑ b : Bool, tick v (pair G (.inr ((i,j),b)))) =
     (if v = .inl i then 1 else 0) + (if v = .inl j then 1 else 0) +
     (if v = anchor true then 1 else 0) + (if v = anchor false then 1 else 0) := by
  rw [Fintype.sum_bool]
  by_cases h : i ≠ j ∧ ¬G.Adj i j
  · have hn : (Sum.inl i : Raw n) ≠ .inl j := by simp [h.1]
    have ha : (anchor true : Raw n) ≠ anchor false := by simp [anchor]
    simp only [pair,ite_eq_left h,ite_true,Bool.false_eq_true,ite_false]
    rw [tick_two _ hn,tick_two _ ha]
    omega
  · have hi : (Sum.inl i : Raw n) ≠ anchor true := by simp [anchor]
    have hj : (Sum.inl j : Raw n) ≠ anchor false := by simp [anchor]
    simp only [pair,ite_eq_right h,ite_true,Bool.false_eq_true,ite_false]
    rw [tick_two _ hi,tick_two _ hj]
    omega

lemma balance (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj] (v : Raw n) :
    (∑ j, tick v (pair G j)) = (∑ j, tick v (pair H j)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  apply congrArg₂ Nat.add
  · rfl
  · conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    rintro ⟨i,j⟩ _
    rw [toggle,toggle]

lemma counted (L : Labels n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (w : Fin (n+4)) :
    (atPoint (P:=encode L G) (k:=k) (.inl w)).card =
    ∑ j, tick (L.pt.symm w) (pair G j) := by
  have he (j : Slot n) :
      (Sum.inl w : Point (encode L G) k) ∈ lineP (encode L G) k (L.ix j) ↔
        L.pt.symm w ∈ pair G j := by
    unfold lineP
    change Sum.inl w ∈ ((pair G (L.ix.symm (L.ix j))).image L.pt).image
      (Sum.inl : Fin (n+4) → Point (encode L G) k) ↔ _
    rw [Equiv.symm_apply_apply]
    constructor
    · intro h
      obtain ⟨x,hx,e⟩ := mem_image.mp h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      have hh := Sum.inl_injective e
      rw [← hh,Equiv.symm_apply_apply]
      exact hi
    · intro h
      exact mem_image.mpr ⟨w,mem_image.mpr ⟨_,h,Equiv.apply_symm_apply _ _⟩,rfl⟩
  let f := fun j : Fin (2+n*n*2) => if
    (Sum.inl w : Point (encode L G) k) ∈ lineP (encode L G) k j then 1 else 0
  have ha : (atPoint (P:=encode L G) (k:=k) (.inl w)).card = ∑ j, f j := by
    simp [atPoint,f,sum_boole]
  rw [ha,← Equiv.sum_comp L.ix f]
  apply sum_congr rfl
  intro j _
  simp only [f,he,tick]

lemma c_eq (L : Labels n) (G H : SimpleGraph (Fin n)) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (k : ℕ) (w : Fin (n+4) ⊕ Fin (3*k)) :
    (atPoint (P:=encode L G) (k:=k) w).card =
    (atPoint (P:=encode L H) (k:=k) w).card := by
  cases w with
  | inl w => rw [counted,counted,balance G H]
  | inr w => rw [dummy,dummy]

end HG.Mask
