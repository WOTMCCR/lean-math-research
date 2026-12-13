import Boundary
import Projective

/-! Distinguish two geometric roots from two roots visible in the base field. -/
open Polynomial
namespace PerfectCuboid
open PolyCharP
theorem split_two_iff_char_two (K : Type*) [Field K] [DecidableEq K] :
    (∃ a b c : K[X], IsNondegCuboid a b c ∧ ¬ Proportional a b c ∧
      a.Splits ∧ a.roots.toFinset.card = 2) ↔ CharP K 2 := by
  rw [CharP.charP_iff_prime_eq_zero Nat.prime_two]
  simp only [Nat.cast_ofNat]
  constructor
  · rintro ⟨a,b,c,h,hp,hs,hr⟩
    by_contra h2
    exact hp (h.proportional_of_splits_roots_card_le_two_odd h2 hs hr.le)
  · intro h2
    let _ : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using h2)
    obtain ⟨h,hp,hr⟩ := charTwo_boundary (K:=K)
    refine ⟨X * (X - 1),1,X,h,hp,?_,?_⟩
    · rw [← C_1 (R:=K)]
      exact Splits.X.mul (Splits.X_sub_C _)
    · rw [hr]; simp

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem rational_two_five :
    let a := (X^6 - 1 : (ZMod 5)[X])
    let b := (X + X^5 : (ZMod 5)[X])
    let c := (2 * (X^6 + 1) : (ZMod 5)[X])
    IsNondegCuboid a b c ∧ ¬ Proportional a b c ∧
      a.roots.toFinset = {1,-1} ∧ a.roots.toFinset.card = 2 ∧ ¬ a.Splits := by
  have h := PolyPythagoras.isNondegCuboid_coprime_five
  have hp := PolyPythagoras.not_proportional_coprime_five
  have hr : (X^6 - 1 : (ZMod 5)[X]).roots.toFinset = {1,-1} := by
    ext x
    rw [Multiset.mem_toFinset, mem_roots h.ne_a, IsRoot.def, eval_sub, eval_one, eval_pow,
      eval_X, Finset.mem_insert, Finset.mem_singleton]
    exact (by decide : ∀ y : ZMod 5, y^6 - 1 = 0 ↔ y = 1 ∨ y = -1) x
  have hd : (X^6 - 1 : (ZMod 5)[X]).roots.toFinset.card = 2 := by
    rw [hr,Finset.card_pair (by decide : (1:ZMod 5) ≠ -1)]
  exact ⟨h,hp,hr,hd,fun hs => hp (h.proportional_of_splits_roots_card_le_two_odd
    (by decide) hs hd.le)⟩

#print axioms split_two_iff_char_two
#print axioms rational_two_five
#print axioms Projective.geometric_four
end PerfectCuboid
