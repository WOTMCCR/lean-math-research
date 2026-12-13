import Runge

/-! Wedge estimates including an effective 1/9-width exceptional window. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3500000
namespace PowerBound
namespace Wedge
variable {n r s t u c : ℕ}

theorem sides (w : Wedge n r s t u) : 4 ≤ s := by
  have e := w.eq
  have d := w.tu
  have lo : (t+1)^2 ≤ u^2 := Nat.pow_le_pow_left d 2
  have a := w.st
  have b := w.sp
  by_contra! le
  have p : 3 ≤ s := by
    by_contra! h
    have z := Nat.pow_le_pow_left (show s ≤ 2 by omega) 2
    nlinarith
  have b9 : s^2 = 9 := by rw [show s=3 by omega];decide
  have t3 : t = 3 := by nlinarith
  rw [t3,b9] at e
  rcases lt_or_ge u 5 with m|m
  · have := Nat.pow_le_pow_left (show u ≤ 4 by omega) 2
    norm_num at *
    omega
  have := Nat.pow_le_pow_left m 2
  norm_num at *
  omega

theorem product (w : Wedge n r s t u) (g : t+c=u) :
    4*c^2*n<s^5 := by
  have p := Nat.mul_pos (Nat.mul_pos w.sp (w.sp.trans_le w.st))
    (w.sp.trans_le (w.st.trans w.tu.le))
  have a := Nat.le_of_dvd p w.div
  have h := Nat.mul_le_mul_left (4*c^2) a
  have lo := Nat.pow_le_pow_left w.sides 2
  have e := diff_sq w.eq g
  have e' : 4*c^2*(t*u)<s^4 := by norm_num at lo;omega
  nlinarith only [h,Nat.mul_lt_mul_of_pos_left e' w.sp]

theorem side_power (w : Wedge n r s t u) : n^2 < 4*s^9 := by
  obtain ⟨c,g⟩ := Nat.exists_eq_add_of_le w.tu.le
  have small := w.short_gap g.symm
  have eq' := w.product g.symm
  apply Nat.lt_of_mul_lt_mul_left (a:=s)
  nlinarith only [Nat.mul_le_mul_right (n^2) small,
    Nat.pow_lt_pow_left eq' (show 2 ≠ 0 by decide)]

theorem ninth (w : Wedge n r s t u) : r^9 < 16*n^5 := by
  have side := Nat.pow_lt_pow_left w.side_power (show 2 ≠ 0 by decide)
  have hi := Nat.pow_lt_pow_left w.gap (show 9 ≠ 0 by decide)
  apply Nat.lt_of_mul_lt_mul_left (a:=n^4)
  nlinarith only [hi,Nat.mul_lt_mul_of_pos_left side (pow_pos w.rp 9)]

theorem narrow (w : Wedge n r s t u) : 16*r<n := by
  have b := Nat.pow_le_pow_left w.sides 2
  nlinarith only [Nat.mul_le_mul_left r b,w.gap]

#print axioms product
#print axioms side_power
#print axioms ninth
#print axioms narrow
end Wedge
end PowerBound
