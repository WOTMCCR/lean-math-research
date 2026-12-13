import Discrete

/-! The leading residual in the second Runge approximation cannot be one. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4500000
namespace PowerBound
namespace Wedge
variable {n r s t u c a P R Z z d : ℕ}

theorem denominator (hz : 0<z) (hc : 0<c) (cz : c ∣ z)
    (eq : 8*z^3 = z^2 + 1520*c^4*z^2 + 1160*c^4*z +
      1024*(c^4)^2*z + 4624*(c^4)^2) : c^4 ∣ z := by
  let a := c^4
  have ea : 8*z^3 = z^2 + 1520*a*z^2 + 1160*a*z +
      1024*a^2*z + 4624*a^2 := eq
  obtain ⟨A,W,cp,hA,hW⟩ := Nat.exists_coprime a z
  let g := a.gcd z
  have gpos : 0<g := Nat.gcd_pos_of_pos_left _ (pow_pos hc 4)
  have prod : a=A*g := hA
  have zp : z=W*g := hW
  have clear : 8*z*W^2 = W^2 + 1520*a*W^2 + 1160*A*W +
      1024*A^2*z + 4624*A^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos gpos 2)
    rw [prod,zp] at ea ⊢
    nlinarith only [ea]
  have sub : 1≤8*z := by omega
  have dv : A ∣ (8*z-1)*W^2 := by
    refine ⟨1520*g*W^2 + 1160*W + 1024*A*z + 4624*A,?_⟩
    rw [prod] at clear
    nlinarith only [clear,congrArg (· * W^2) (Nat.sub_add_cancel sub)]
  have dn : A ∣ 8*z-1 := (cp.pow_right 2).dvd_of_dvd_mul_right dv
  have cop : c.Coprime (8*z-1) := by
    apply Nat.coprime_iff_gcd_eq_one.mpr
    apply Nat.eq_one_of_dvd_one
    have h1 := dvd_trans (Nat.gcd_dvd_left c (8*z-1)) cz
    apply (Nat.dvd_add_iff_right (Nat.gcd_dvd_right c (8*z-1))).mpr
    rw [Nat.sub_add_cancel sub]
    exact dvd_mul_of_dvd_right h1 _
  have ca : A.Coprime (8*z-1) := (cop.pow_left 4).of_dvd_left (show A ∣ c^4 from ⟨g,prod⟩)
  have one : A=1 := by
    have e := Nat.dvd_gcd (dvd_refl A) dn
    rw [ca.gcd_eq_one] at e
    exact Nat.eq_one_of_dvd_one e
  change a ∣ z
  rw [prod,zp,one,one_mul]
  exact Nat.dvd_mul_left _ _

theorem discriminant_impossible (hd : 0<d) (hc : 0<c)
    (e : 8*d^3*c^4 = d^2+1520*d^2*c^4+1160*d+1024*d*c^4+4624) :
    False := by
  have side : 191 ≤ d := by
    by_contra! le
    have h : d≤190 := by omega
    nlinarith only [e,Nat.mul_le_mul_right (d^2*c^4) h,hd,Nat.zero_le (d^2),Nat.zero_le (d*c^4)]
  by_cases t : d=191
  · rw [t] at e
    norm_num at e
    omega
  have h : 192 ≤ d := by omega
  have p : 1≤c^4 := pow_pos hc _
  have m : 1160*d+4624 ≤ 7*d^2 := by nlinarith only [h,Nat.mul_le_mul_right d h]
  have b : 8*d^2+1024*d*c^4 < 16*d^2*c^4 := by
    nlinarith only [Nat.mul_le_mul_right (d*c^4) h,Nat.mul_le_mul_left (d^2) p,
      pow_pos hd 2]
  nlinarith only [e,b,m,Nat.mul_le_mul_right (d^2*c^4) h]

theorem not_one (e : s^2+t^2=u^2+1) (g : t+c=u) (cp : 0<c)
    (sq : R^2+(t*u)^2+s^2*u^2 = (s*t*u)^2+s^2*t^2)
    (pp : 64*c^2*s*R+1 + 40*s^4 + 16*c^4*s^2 + 120*c^4 + 5 =
      16*s^6 + 30*s^2) : False := by
  let z := c*(2*t+c)
  have pos : 0<z := Nat.mul_pos cp (by omega)
  have z1 : s^2=z+1 := by
    unfold z
    rw [←g] at e
    nlinarith only [e]
  have h := runge_two e g sq pp
  have disc : 8*z^3 = z^2 + 1520*c^4*z^2 + 1160*c^4*z +
      1024*(c^4)^2*z + 4624*(c^4)^2 := by
    have a : s^4=(z+1)^2 := by rw [←z1];ring
    have b : s^6=(z+1)^3 := by rw [←z1];ring
    rw [a,b,z1] at pp
    rw [a,z1] at h
    nlinarith only [pp,h]
  obtain ⟨d,hod⟩ := denominator pos cp (show c ∣ z from Nat.dvd_mul_right _ _) disc
  have pd : 0<d := by
    by_contra! no
    rw [hod,show d=0 by omega,mul_zero] at pos
    omega
  apply discriminant_impossible pd cp
  apply Nat.eq_of_mul_eq_mul_left (pow_pos (pow_pos cp 4) 2)
  rw [hod] at disc
  nlinarith only [disc]

#print axioms denominator
#print axioms discriminant_impossible
#print axioms not_one
end Wedge
end PowerBound
