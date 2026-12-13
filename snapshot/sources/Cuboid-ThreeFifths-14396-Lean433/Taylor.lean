import PowerProfile

/-! Integer Taylor identity, up to, but not including, the X⁶ term. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 5000000
namespace PowerBound
namespace Wedge
variable {X L Z s D : ℤ}

theorem taylor6 (ds : D=s^2-1) (dd : X^2 ∣ D)
    (dx : X^2 ∣ 2*(s-1)) (dz : X^2 ∣ Z) (modulus : X^6 ∣ L*D+Z*s^2) :
    X^6 ∣ 8*(8*L^2*s-(8*L^2-4*Z*L+3*Z^2)) := by
  have d1 : X^6 ∣ L^2*D+L*Z-Z^2 := by
    have a : X^6 ∣ (L-Z)*(L*D+Z*s^2) := dvd_mul_of_dvd_right modulus _
    have b := mul_dvd_mul (pow_dvd_pow_of_dvd dz 2) dd
    rw [←pow_mul,←pow_add] at b
    have t : L^2*D+L*Z-Z^2 = (L-Z)*(L*D+Z*s^2)+Z^2*D := by rw [ds];ring
    rw [t]
    exact Int.dvd_add a b
  have d2 : X^6 ∣ L^2*D^2-Z^2 := by
    have a : X^6 ∣ (L*D-Z)*(L*D+Z*s^2) := dvd_mul_of_dvd_right modulus _
    have b := mul_dvd_mul (Int.dvd_sub (dvd_mul_of_dvd_right dd L) dz) (mul_dvd_mul dz dd)
    rw [←pow_add,←pow_add] at b
    have t : L^2*D^2-Z^2 = (L*D-Z)*(L*D+Z*s^2)-(L*D-Z)*(Z*D) := by rw [ds];ring
    rw [t]
    exact Int.dvd_sub a b
  have d3 := pow_dvd_pow_of_dvd dx 3
  rw [←pow_mul] at d3
  have t : 8*(8*L^2*s-(8*L^2-4*Z*L+3*Z^2)) =
      32*(L^2*D+L*Z-Z^2)-8*(L^2*D^2-Z^2)+(2*(s-1))^3*(s+3)*L^2 := by rw [ds];ring
  rw [t]
  exact Int.dvd_add (Int.dvd_sub (dvd_mul_of_dvd_right d1 _) (dvd_mul_of_dvd_right d2 _))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left d3 _) _)

theorem taylor_sign (dd : X^2 ∣ s^2-1)
    (dx : X^2 ∣ 2*(s-1) ∨ X^2 ∣ 2*(s+1)) (dz : X^2 ∣ Z)
    (modulus : X^6 ∣ L*(s^2-1)+Z*s^2) :
    X^6 ∣ 8*(8*L^2*s-(8*L^2-4*Z*L+3*Z^2)) ∨
    X^6 ∣ 8*(8*L^2*s+(8*L^2-4*Z*L+3*Z^2)) := by
  rcases dx with a|a
  · exact Or.inl (taylor6 rfl dd a dz modulus)
  have b : X^2 ∣ 2*(-s-1) := by
    rw [show 2*(-s-1) = -(2*(s+1)) by ring]
    exact Int.dvd_neg.mpr a
  have f : X^6 ∣ L*(s^2-1)+Z*(-s)^2 := by rw [neg_sq];exact modulus
  have d := taylor6 (by rw [neg_sq]) dd b dz f
  right
  rw [show 8*(8*L^2*s+(8*L^2-4*Z*L+3*Z^2)) =
      -(8*(8*L^2*(-s)-(8*L^2-4*Z*L+3*Z^2))) by ring]
  exact Int.dvd_neg.mpr d

theorem taylor_bound {D W P : ℤ} (wp : 0<W) (pp : 0<P) (ne : W ≠ P)
    (dv : D ∣ 8*(W-P) ∨ D ∣ 8*(W+P)) : D≤8*(W+P) := by
  rcases dv with a|a
  · rcases lt_or_gt_of_ne ne with b|b
    · have h := Int.le_of_dvd (by omega : 0 < -(8*(W-P))) (Int.dvd_neg.mpr a)
      omega
    have h := Int.le_of_dvd (by omega : 0<8*(W-P)) a
    omega
  exact Int.le_of_dvd (by omega) a

#print axioms taylor6
#print axioms taylor_sign
end Wedge
end PowerBound
