import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity.Basic

set_option autoImplicit false
set_option maxHeartbeats 3500000

namespace PrimeBrick.Logs

open Real

theorem log_top {x : ℝ} (hx : 1333 ≤ x) : log x ≤ x/100 := by
  have hx0 : 0 < x := by linarith
  have hh := log_le_sub_one_of_pos (by positivity : 0 < x/(2^8))
  rw [log_div hx0.ne' (by positivity), log_pow] at hh
  push_cast at hh
  have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  linarith

theorem growth_conflict {x v : ℝ} (hx : 1333 ≤ x) (hv : 4 ≤ v)
    (hlarge : x^8 < 226800*v) :
    1000000000000000 * log x ^ 2 * (1 + log (2*v)) < 2*v := by
  have hx0 : 0 < x := by linarith
  have hv0 : 0 < v := by linarith
  have hl0 : 0 < log x := log_pos (by linarith)
  have hb0 : 0 < 1 + log (2*v) := by
    have := log_nonneg (show 1 ≤ 2*v by linarith)
    linarith
  have hlog := log_top hx
  have h1 : 1000000000000000 * log x ^ 2 ≤ 100000000000*x^2 := by
    have hh := pow_le_pow_left₀ hl0.le hlog 2
    linarith only [hh]
  have h2 : 1 + log (2*v) ≤ 2*v / x^8 + 8*(x/100) := by
    have hh := log_le_sub_one_of_pos (by positivity : 0 < 2*v/x^8)
    rw [log_div (by positivity) (by positivity), log_pow] at hh
    push_cast at hh
    linarith only [hlog, hh]
  have h3 : 100000000000*x^2*(2*v/x^8) < v := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity)).mpr
    have hh : (200000000000:ℝ) < x^6 := by
      have hpow := pow_le_pow_left₀ (by norm_num) hx 6
      linarith only [hpow]
    have hy := mul_lt_mul_of_pos_right hh (show 0 < v*x^2 by positivity)
    linarith only [hy]
  have h4 : 100000000000*x^2*(8*(x/100)) < v := by
    have hh : (1814400000000000:ℝ) < x^5 := by
      have hpow := pow_le_pow_left₀ (by norm_num) hx 5
      linarith only [hpow]
    have hy := mul_lt_mul_of_pos_right hh (show 0 < x^3 by positivity)
    linarith only [hy, hlarge]
  calc
    _ ≤ 100000000000*x^2*(2*v/x^8+8*(x/100)) :=
      mul_le_mul h1 h2 hb0.le (by positivity)
    _ < _ := by rw [mul_add]; linarith only [h3,h4]

#print axioms growth_conflict

end PrimeBrick.Logs
