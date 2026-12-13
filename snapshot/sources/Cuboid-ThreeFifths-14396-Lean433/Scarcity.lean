import Residual

/-! The exceptional window is sub-unit and actually shrinks to zero.
The degree-27 bound is uniform; no asymptotic assumptions are needed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4800000

namespace PowerBound
namespace Wedge
variable {n r s t u c a P R Z z j : ℕ}

theorem room (w : Wedge n r s t u) (g : t+c=u) :
    ∃ P, P+40*s^4+16*c^4*s^2+120*c^4+5=16*s^6+30*s^2 ∧ 12*s^6≤P := by
  have v : 2*c < s := by
    have e := w.eq
    rw [←g] at e
    apply Nat.lt_of_mul_lt_mul_left (a:=s)
    nlinarith only [e,Nat.mul_le_mul_right c w.st,Nat.zero_le (c^2)]
  have h : 16*c^4 ≤ s^4 := by nlinarith only [Nat.pow_le_pow_left v.le 4]
  have lo : 16≤s^2 := Nat.pow_le_pow_left w.sides 2
  have m : 12*s^6 + (40*s^4+16*c^4*s^2+120*c^4+5) ≤ 16*s^6+30*s^2 := by
    nlinarith only [h,lo,Nat.mul_le_mul_right (s^2) h,Nat.mul_le_mul_left (s^4) lo,
      Nat.zero_le (s^4)]
  obtain ⟨P,hp⟩ := Nat.exists_eq_add_of_le
    (show 40*s^4+16*c^4*s^2+120*c^4+5 ≤ 16*s^6+30*s^2 by omega)
  exact ⟨P,by omega,by omega⟩

theorem below (ha : 0<a) (hs : 16 ≤ s^2)
    (eq : P^2+(7552*a+44)*s^2 = Z^2+
      (6080*a+20)*s^4 + 4096*a^2*s^2 + 14400*a^2+1200*a+25) : Z < P := by
  by_contra! b
  have i : 2*s^2 ≤ s^4 := by
    have : 2 ≤ s^2 := by omega
    nlinarith only [Nat.mul_le_mul_left (s^2) this]
  nlinarith only [eq,Nat.pow_le_pow_left b 2,i,Nat.mul_le_mul_left a i,
    Nat.mul_le_mul_right (s^2) (show 1 ≤ a from ha),Nat.zero_le (a^2*s^2),
    Nat.zero_le (a^2),ha,Nat.zero_le (s^2)]

theorem lower (w : Wedge n r s t u) (g : t+c=u)
    (sq : R^2+(t*u)^2+s^2*u^2 = (s*t*u)^2+s^2*t^2)
    (pp : P+40*s^4+16*c^4*s^2+120*c^4+5=16*s^6+30*s^2) :
    64*c^2*s*R + c + 1 ≤ P := by
  have cp : 0<c := by have := w.tu;omega
  have h := runge_two w.eq g sq pp
  have lt := below (pow_pos cp 4) (Nat.pow_le_pow_left w.sides 2) h
  obtain ⟨j,je⟩ := Nat.exists_eq_add_of_le (show 64*c^2*s*R+1≤P from lt)
  have pj : 0<j := by
    by_contra! lo
    rw [je,show j=0 by omega,add_zero] at pp
    exact not_one w.eq g cp sq pp
  let z := c*(2*t+c)
  have z1 : s^2=z+1 := by
    have e := w.eq
    unfold z
    rw [←g] at e
    nlinarith only [e]
  have d : c ∣ j := by
    have a : s^4=(z+1)^2 := by rw [←z1];ring
    have b : s^6=(z+1)^3 := by rw [←z1];ring
    have f : c*(64*c*s*R+16*c^3*s^2+120*c^3+2*(2*t+c))+j=
        c*(16*c^2*(2*t+c)^3+8*c*(2*t+c)^2) := by
      rw [a,b,z1] at pp
      rw [z1]
      unfold z at pp ⊢
      nlinarith only [pp,je]
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right c _)).mpr
    rw [f]
    exact Nat.dvd_mul_right _ _
  have le := Nat.le_of_dvd pj d
  omega

theorem residual_bound (ha : 0<a) (hs : 16≤s^2) (h : s^2≤196*a)
    (big : 12*s^6 ≤ P) (lo : Z+c+1≤P)
    (eq : P^2+(7552*a+44)*s^2 = Z^2+
      (6080*a+20)*s^4 + 4096*a^2*s^2 + 14400*a^2+1200*a+25) :
    c*s^4 ≤ 131072*a^2 := by
  have diff : Z^2+12*c*s^6 ≤ P^2 := by
    have v : Z+c≤P := by omega
    nlinarith only [Nat.mul_le_mul_left P v,Nat.mul_le_mul_left c big,
      Nat.mul_le_mul_left Z (show Z≤P by omega)]
  have a1 : (6080*a+20)*s^4 ≤ 1195600*a^2*s^2 := by
    nlinarith only [Nat.mul_le_mul_right (s^4) (show 1≤a from ha),
       Nat.mul_le_mul_left (a*s^2) h]
  have a2 : 14400*a^2+1200*a+25 ≤ 1000*a^2*s^2 := by
    nlinarith only [Nat.mul_le_mul_left (a^2) hs,Nat.mul_le_mul_left a (show 1≤a from ha),ha]
  apply Nat.le_of_mul_le_mul_left _ (show 0<12*s^2 by omega)
  nlinarith only [eq,diff,a1,a2,Nat.zero_le ((7552*a+44)*s^2),Nat.zero_le (a^2*s^2)]

theorem sublinear (w : Wedge n r s t u) (g : t+c=u) : s^4 ≤ 131072*c^7 := by
  have cp : 0<c := by have := w.tu;omega
  obtain ⟨R,sq⟩ := w.sq
  obtain ⟨P,pp,big⟩ := w.room g
  have lo := w.lower g sq pp
  have sc : s^2 ≤ 196*c^4 := by nlinarith only [Nat.pow_le_pow_left (w.shorter_gap g).le 2]
  have rb := residual_bound (pow_pos cp 4) (Nat.pow_le_pow_left w.sides 2) sc big lo
    (runge_two w.eq g sq pp)
  apply Nat.le_of_mul_le_mul_left _ cp
  nlinarith only [rb]

theorem twist (w : Wedge n r s t u) : n^7<1048576*s^27 := by
  obtain ⟨c,g⟩ := Nat.exists_eq_add_of_le w.tu.le
  have h := Nat.pow_le_pow_left (w.sublinear g.symm) 2
  have l := Nat.pow_lt_pow_left (w.product g.symm) (show 7 ≠ 0 by decide)
  apply Nat.lt_of_mul_lt_mul_left (a:=s^8)
  nlinarith only [l,Nat.mul_le_mul_left (n^7) h]

theorem scarcity (w : Wedge n r s t u) : r^27 < 1099511627776*n^13 := by
  have h := Nat.pow_lt_pow_left w.twist (show 2 ≠ 0 by decide)
  have l := Nat.pow_lt_pow_left w.gap (show 27 ≠ 0 by decide)
  apply Nat.lt_of_mul_lt_mul_left (a:=n^14)
  nlinarith only [l,Nat.mul_lt_mul_of_pos_left h (pow_pos w.rp 27)]

#print axioms lower
#print axioms sublinear
#print axioms twist
#print axioms scarcity
end Wedge

variable {p m : ℕ}
theorem Exception.scarcity (h : Exception p m) :
    (2*m^2-p^2)^27 < 2^40*m^26 := by
  obtain ⟨s,t,u,w⟩ := h.model
  nlinarith only [w.scarcity]

end PowerBound

namespace EulerBrick
variable {a b c : ℕ+} {p m : ℕ}

theorem IsPerfectCuboid.prime_scarcity (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (u : ℕ+) (hu : u = a ∨ u = b ∨ u = c)
    (hp : p.Prime) (ha : normalizedEdge u = p*m) (hm : m < p) :
    p = Nat.sqrt (2*m^2) ∧ 0 < 2*m^2-p^2 ∧ (2*m^2-p^2)^27 < 2^40*m^26 := by
  obtain e := (h.all_edge_prime_alternative hprim u hu hp ha).resolve_left (not_le.mpr hm)
  exact ⟨e.floor,Nat.sub_pos_of_lt e.below,e.scarcity⟩

end EulerBrick
#print axioms EulerBrick.IsPerfectCuboid.prime_scarcity
