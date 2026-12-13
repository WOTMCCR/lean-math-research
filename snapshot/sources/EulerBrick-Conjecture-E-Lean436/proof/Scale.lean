import LogGrowth

set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace PrimeBrick.Logs

open Real

theorem constant3 :
    (1.4:ℝ)*30^(3+3 : ℕ)*(3:ℝ)^(4.5:ℝ) ≤ 300000000000 := by
  have h := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
    (by norm_num : (4.5:ℝ) ≤ ((5:ℕ):ℝ))
  rw [Real.rpow_natCast] at h
  linarith only [h]

theorem coarse {D x v : ℝ} (hD : 1 ≤ D) (hD' : D ≤ 2) (hx : 1333 ≤ x) (hv : 4 ≤ v) :
    1.4*30^(3+3 : ℕ)*(3:ℝ)^(4.5:ℝ) * D^2 * (1+log D) * (1+log (2*v)) * (256*log x^3)
      ≤ 1000000000000000*log x^3*(1+log (2*v)) := by
  have hD0 : 0<D := by linarith
  have hD2 : D^2≤4 := by nlinarith only [hD,hD']
  have hD3 : 0 ≤ 1+log D := by linarith only [log_nonneg hD]
  have hD4 : 1+log D ≤ 2 := by linarith only [log_le_sub_one_of_pos hD0,hD']
  have hL := log_pos (show 1<x by linarith)
  have hB : 0<1+log (2*v) := by linarith only [log_nonneg (show 1 ≤ 2*v by linarith)]
  have h1 := mul_le_mul constant3 hD2 (sq_nonneg D) (by norm_num)
  have h2 := mul_le_mul h1 hD4 hD3 (by norm_num)
  have h3 := mul_le_mul_of_nonneg_right h2 hB.le
  have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 256*log x^3 by positivity)
  linarith only [h4, mul_pos (pow_pos hL 3) hB]

theorem contra {D x v L : ℝ} (hD : 1 ≤ D) (hD' : D ≤ 2)
    (hx : 1333 ≤ x) (hv : 4 ≤ v) (hlarge : x^8 < 226800*v)
    (hhi : L ≤ -(2*v)*log x)
    (hlo : -(1.4*30^(3+3 : ℕ)*(3:ℝ)^(4.5:ℝ)*D^2*(1+log D)*(1+log (2*v))*(256*log x^3)) < L) :
    False := by
  have hc := coarse hD hD' hx hv
  have hg := growth_conflict hx hv hlarge
  have hl := log_pos (show 1<x by linarith)
  have hh := mul_lt_mul_of_pos_right hg hl
  linarith only [hhi,hlo,hc,hh]

#print axioms constant3
#print axioms coarse
#print axioms contra

end PrimeBrick.Logs
