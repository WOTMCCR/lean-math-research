import LeanPlayground.PerfectCuboid.PolyCharP

/-! The characteristic bound in the two-root obstruction cannot be dropped. -/
open Polynomial
namespace PerfectCuboid.PolyCharP
variable {K : Type*} [Field K] [CharP K 2]

theorem charTwo_boundary [DecidableEq K] :
    let a : K[X] := X * (X - 1)
    IsNondegCuboid a 1 X ∧ ¬ Proportional a 1 X ∧ a.roots.toFinset = {0,1} := by
  have hn : (X - 1 : K[X]) ≠ 0 := by simpa only [C_1] using X_sub_C_ne_zero (1:K)
  have h : (X * (X - 1) : K[X]) ≠ 0 := mul_ne_zero X_ne_zero hn
  have hd : (X * (X - 1) : K[X]).natDegree = 2 := by
    rw [natDegree_mul X_ne_zero hn, natDegree_X, ← C_1 (R:=K), natDegree_X_sub_C]
  dsimp only
  refine ⟨(isNondegCuboid_iff_of_charTwo h one_ne_zero X_ne_zero).2 ⟨?_,?_,?_,?_⟩,
    not_proportional_of_natDegree_ne h one_ne_zero (by rw [hd, natDegree_one];decide),?_⟩
  · intro e
    rw [e,natDegree_one] at hd; contradiction
  · intro e
    rw [e,natDegree_X] at hd; contradiction
  · intro e
    have := congrArg natDegree e
    simp at this
  · intro e
    have := congrArg (eval (0:K)) e
    simp at this
  · rw [roots_mul h, roots_X, ← C_1 (R:=K), roots_X_sub_C]
    simp

#print axioms charTwo_boundary
end PerfectCuboid.PolyCharP
