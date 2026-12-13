import Matveev.Liouville
import Matveev.HeightArith
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 4500000

namespace PrimeBrick.Logs

open Polynomial IntermediateField Real Height

theorem root_field {x : ℕ} {y : ℝ} (hy : y^2 = (x:ℝ)^2+1) :
    ∃ (K : IntermediateField ℚ ℝ) (_ : NumberField K) (z : K),
      Module.finrank ℚ K ≤ 2 ∧ K.val z = y ∧ z^2 = (x:K)^2+1 := by
  let c := (x:ℚ)^2+1
  let f := (X^2 - C c : ℚ[X])
  have hm : f.Monic := monic_X_pow_sub_C c (by decide)
  have hz : aeval y f = 0 := by
    simp [f, c, hy]
  have hi : IsIntegral ℚ y := ⟨f,hm,hz⟩
  let K := IntermediateField.adjoin ℚ ({y}:Set ℝ)
  have hfin : FiniteDimensional ℚ K := adjoin.finiteDimensional hi
  let z : K := ⟨y, mem_adjoin_simple_self ℚ y⟩
  refine ⟨K, NumberField.of_module_finite ℚ K, z, ?_, rfl, ?_⟩
  · have hd := Polynomial.natDegree_le_natDegree (minpoly.min ℚ y hm hz)
    rw [show f.natDegree = 2 from natDegree_X_pow_sub_C c] at hd
    exact (adjoin.finrank hi).trans_le hd
  · apply K.val.injective
    rw [map_pow, show K.val.toRingHom z = y from rfl, hy, map_add, map_pow, map_natCast, map_one]

variable {K : Type*} [Field K] [NumberField K]

theorem abs_log_bound (σ : K →+* ℝ) (a : K) :
    |log (σ a)| ≤ logHeight₁ a := by
  let τ := Complex.ofRealHom.comp σ
  have hl := Matveev.neg_logHeight₁_le_log_norm τ a
  have hu := Matveev.log_norm_le_logHeight₁ τ a
  have he : ‖τ a‖ = |σ a| := by
    change ‖((σ a : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [he, log_abs] at hl hu
  exact abs_le.mpr ⟨hl,hu⟩

theorem log_two_half : (1:ℝ)/2 ≤ log 2 := by
  have hx := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<(2:ℝ)⁻¹)
  rw [log_inv] at hx
  linarith

theorem heights (hD : Module.finrank ℚ K ≤ 2) {x : ℕ} (hx : 1333 ≤ x)
    {z : K} (hz : z^2 = (x:K)^2+1) :
    logHeight₁ ((x:K)+z) ≤ 8*log x ∧ logHeight₁ (x:K) ≤ 2*log x ∧
    logHeight₁ (((x:K)^2-1)/(2*x*((x:K)^2+1))) ≤ 16*log x := by
  have hxl : log 2 ≤ log x := log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ x))
  have hD' : (totalWeight K : ℝ) ≤ 2 := by
    rw [NumberField.totalWeight_eq_finrank]
    exact_mod_cast hD
  have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h0 : (totalWeight K : ℝ)*log 2 ≤ 2*log x :=
    mul_le_mul hD' hxl h2 (by norm_num)
  have hx' : logHeight₁ (x:K) ≤ 2*log x :=
    (Matveev.logHeight₁_natCast_le x).trans (mul_le_mul_of_nonneg_right hD' (h2.trans hxl))
  have h2' : logHeight₁ (2:K) ≤ 2*log x := by
    have h2'' := Matveev.logHeight₁_natCast_le (K:=K) 2
    push_cast at h2''
    exact h2''.trans h0
  have hplus := logHeight₁_add_le ((x:K)^2) 1
  have hminus := logHeight₁_sub_le ((x:K)^2) 1
  rw [logHeight₁_pow, logHeight₁_one] at hplus hminus
  push_cast at hplus hminus
  have hz' := logHeight₁_pow z 2
  rw [hz] at hz'
  push_cast at hz'
  refine ⟨?_,hx',?_⟩
  · have ha := logHeight₁_add_le (x:K) z
    linarith only [ha, h0, hplus, hz', h2, hxl, hx']
  · rw [div_eq_mul_inv]
    refine (logHeight₁_mul_le _ _).trans ?_
    rw [logHeight₁_inv]
    have hb := logHeight₁_mul_le (2:K) x
    have hc := logHeight₁_mul_le (2*(x:K)) ((x:K)^2+1)
    linarith only [h0, hplus, hminus, hx', h2', hb, hc]

#print axioms root_field
#print axioms abs_log_bound
#print axioms heights

end PrimeBrick.Logs
