import Quadratic
import Orbit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option maxHeartbeats 4500000

namespace PrimeBrick.Logs

open Real

theorem orbit_closed (x : ℕ) {y : ℝ} (hy : y^2=(x:ℝ)^2+1) (n : ℕ) :
    (x+y)^(2*n+1) = y*(u ((x:ℤ)^2) n : ℝ) + x*(w ((x:ℤ)^2) n : ℝ) ∧
    (y-x)^(2*n+1) = y*(u ((x:ℤ)^2) n : ℝ) - x*(w ((x:ℤ)^2) n : ℝ) := by
  induction n with
  | zero => simp [u_zero, w_zero, add_comm]
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+2 by omega, pow_add _ (2*n+1) 2, pow_add (y-x) (2*n+1) 2, ih.1, ih.2,
      u_succ, w_succ]
    push_cast
    constructor
    · linear_combination (y*(u ((x:ℤ)^2) n : ℝ) + x*(w ((x:ℤ)^2) n : ℝ) +
        2*x*(u ((x:ℤ)^2) n : ℝ))*hy
    · linear_combination (y*(u ((x:ℤ)^2) n : ℝ) - x*(w ((x:ℤ)^2) n : ℝ) -
        2*x*(u ((x:ℤ)^2) n : ℝ))*hy

theorem tail_bound {x y : ℝ} (hx : 1333 ≤ x) (hy : y^2=x^2+1) (hy0 : 0 ≤ y) (n : ℕ) :
    0 < 4*x - (x^2-1)*(y-x)^(2*n+1) ∧
    4*x - (x^2-1)*(y-x)^(2*n+1) < 2*x*(x^2+1) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x^2-1 := by nlinarith only [hx]
  have hd : 0 < y-x := by nlinarith
  have hsmall : x*(y-x) < 1 := by
    have h1 := mul_pos (show 0 < y by linarith) hd
    nlinarith only [h1,hy]
  have hd1 : y-x ≤ 1 := by
    nlinarith only [hsmall,mul_nonneg (show 0 ≤ x-1 by linarith) hd.le]
  have hd2 : (y-x)^(2*n+1) ≤ y-x := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hd.le (pow_le_one₀ hd.le hd1)
  have hterm := mul_le_mul_of_nonneg_left hd2 hx1.le
  have hxn := mul_lt_mul_of_pos_left hsmall hx0
  have hpos := mul_pos hx1 (pow_pos hd (2*n+1))
  constructor
  · linarith only [hterm,hxn,hx0,hd]
  · linarith only [hpos,mul_pos hx0 hx1]

noncomputable def approx (x y : ℝ) (n v : ℕ) : ℝ :=
  (x+y)^(2*n+1) * (x^(2*v))⁻¹ * ((x^2-1)/(2*x*(x^2+1)))

theorem orbit_approx {x n v : ℕ} (hx : 1333 ≤ x) {y : ℝ}
    (hy : y^2=(x:ℝ)^2+1) (hy0 : 0 ≤ y)
    (h : ((x:ℤ)^2-1)*w ((x:ℤ)^2) n = ((x:ℤ)^2+1)*((x:ℤ)^2)^v-2) :
    approx x y n v ≠ 1 ∧
    log |approx x y n v - 1| ≤ -(2*(v:ℝ))*log x := by
  have hx' : 1333 ≤ (x:ℝ) := by exact_mod_cast hx
  have hx0 : 0 < (x:ℝ) := by linarith
  let T : ℝ := 2*x*((x:ℝ)^2+1)*(x:ℝ)^(2*v)
  let S : ℝ := 4*x-((x:ℝ)^2-1)*(y-x)^(2*n+1)
  have hT : 0 < T := by unfold T; positivity
  have hs : 0 < S ∧ S < 2*x*((x:ℝ)^2+1) := tail_bound hx' hy hy0 n
  have hw := congrArg (fun z : ℤ => (z:ℝ)) h
  push_cast at hw
  obtain ⟨hu,hv⟩ := orbit_closed x hy n
  have hxv : (x:ℝ)^(2*v) = ((x:ℝ)^2)^v := pow_mul _ _ _
  have hr : approx x y n v * T = (x+y)^(2*n+1)*((x:ℝ)^2-1) := by
    unfold approx T
    field_simp
  have hsub : (approx x y n v - 1)*T = -S := by
    rw [sub_mul, hr, one_mul]
    unfold T S
    rw [hxv, hu, hv]
    linear_combination 2*x*hw
  have hsign : approx x y n v - 1 < 0 := by
    by_contra! hge
    have := mul_nonneg hge hT.le
    linarith only [hsub, this, hs.1]
  have hbound : |approx x y n v - 1| ≤ ((x:ℝ)^(2*v))⁻¹ := by
    rw [abs_of_neg hsign]
    apply le_of_mul_le_mul_right _ hT
    rw [neg_mul, hsub, neg_neg]
    have hi : ((x:ℝ)^(2*v))⁻¹ * T = 2*x*((x:ℝ)^2+1) := by
      unfold T
      field_simp
    rw [hi]
    exact hs.2.le
  have hl := log_le_log (abs_pos.mpr hsign.ne) hbound
  rw [log_inv,log_pow] at hl
  push_cast at hl
  exact ⟨(sub_ne_zero.mp hsign.ne),by linarith only [hl]⟩

#print axioms orbit_closed
#print axioms tail_bound
#print axioms orbit_approx

end PrimeBrick.Logs
