module
public import GapUpper

@[expose] public section
namespace Gap.Chain
open Finset SimpleGraph

/-- The 6-vertex tiles are numbered 6i+1 through 6i+6. Two extra
degree-one vertices of the overall chain are at its two ends, 0 and 6c+1. -/
abbrev V (c : ℕ) := Fin (6*c+2)

def outer (c x : ℕ) : Prop := x = 0 ∨ x = 6*c+1 ∨ x%6 = 5 ∨ x%6 = 0

instance (c x : ℕ) : Decidable (outer c x) := by unfold outer; infer_instance

def row (c x : ℕ) : Finset ℕ :=
  if x = 0 then {1}
  else if x = 6*c+1 then {x-4}
  else if x%6 = 0 then {x-2}
  else if x%6 = 1 then {x-4,x+1,x+3}
  else if x%6 = 2 then {x-1,x+1,x+3}
  else if x%6 = 3 then {x-1,x+1,x+4}
  else if x%6 = 4 then {x-3,x-1,x+2}
  else {x-3}


variable {c i : ℕ}

lemma initial (c : ℕ) : row c 0 = {1} := by simp [row]
lemma terminal (c : ℕ) : row c (6*c+1) = {6*c-3} := by
  simp [row,show 6*c+1-4 = 6*c-3 by omega]

lemma form1 (hi : i < c) : row c (6*i+1) = {6*i-3,6*i+2,6*i+4} := by
  rw [row,ite_eq_right (show 6*i+1 ≠ 0 by omega),ite_eq_right (show 6*i+1 ≠ 6*c+1 by omega),
    show (6*i+1)%6 = 1 by omega,show 6*i+1-4 = 6*i-3 by omega]
  simp

lemma form2 (_hi : i < c) : row c (6*i+2) = {6*i+1,6*i+3,6*i+5} := by
  rw [row,ite_eq_right (show 6*i+2 ≠ 0 by omega),ite_eq_right (show 6*i+2 ≠ 6*c+1 by omega),
    show (6*i+2)%6 = 2 by omega,show 6*i+2-1 = 6*i+1 by omega]
  simp

lemma form3 (_hi : i < c) : row c (6*i+3) = {6*i+2,6*i+4,6*(i+1)+1} := by
  rw [row,ite_eq_right (show 6*i+3 ≠ 0 by omega),ite_eq_right (show 6*i+3 ≠ 6*c+1 by omega),
    show (6*i+3)%6 = 3 by omega,show 6*i+3-1 = 6*i+2 by omega,
    show 6*i+3+4 = 6*(i+1)+1 by omega]
  simp

lemma form4 (_hi : i < c) : row c (6*i+4) = {6*i+1,6*i+3,6*i+6} := by
  rw [row,ite_eq_right (show 6*i+4 ≠ 0 by omega),ite_eq_right (show 6*i+4 ≠ 6*c+1 by omega),
    show (6*i+4)%6 = 4 by omega,show 6*i+4-3 = 6*i+1 by omega,
    show 6*i+4-1 = 6*i+3 by omega]
  simp

lemma form5 (_hi : i < c) : row c (6*i+5) = {6*i+2} := by
  rw [row,ite_eq_right (show 6*i+5 ≠ 0 by omega),ite_eq_right (show 6*i+5 ≠ 6*c+1 by omega),
    show (6*i+5)%6 = 5 by omega,show 6*i+5-3 = 6*i+2 by omega]
  simp

lemma form6 (_hi : i < c) : row c (6*i+6) = {6*i+4} := by
  rw [row,ite_eq_right (show 6*i+6 ≠ 0 by omega),ite_eq_right (show 6*i+6 ≠ 6*c+1 by omega),
    show (6*i+6)%6 = 0 by omega,show 6*i+6-2 = 6*i+4 by omega]
  simp

lemma index {x : ℕ} (hx : x < 6*c+2) :
    x = 0 ∨ x = 6*c+1 ∨ ∃ i < c,
      x = 6*i+1 ∨ x = 6*i+2 ∨ x = 6*i+3 ∨ x = 6*i+4 ∨ x = 6*i+5 ∨ x = 6*i+6 := by
  by_cases h : x = 0 ∨ x = 6*c+1
  · exact h.imp_right Or.inl
  exact Or.inr (Or.inr ⟨(x-1)/6,by omega,by omega⟩)

end Gap.Chain
