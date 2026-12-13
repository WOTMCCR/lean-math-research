import Finite512

/-! The exceptional prime must lie within half a unit below √2m.
In fact the positive Pell remainder r is strictly below m. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4200000

namespace PowerBound
namespace Wedge
variable {n r s t u c a P R Z j : ℕ}

theorem lower_even (w : Wedge n r s t u) (g : t+c=u)
    (sq : R^2+(t*u)^2+s^2*u^2 = (s*t*u)^2+s^2*t^2)
    (pp : P+40*s^4+16*c^4*s^2+120*c^4+5=16*s^6+30*s^2) :
    64*c^2*s*R + 2*c + 1 ≤ P := by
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
  have d : 2*c ∣ j := by
    have a : s^4=(z+1)^2 := by rw [←z1];ring
    have b : s^6=(z+1)^3 := by rw [←z1];ring
    have f : 2*c*(32*c*s*R+8*c^3*s^2+60*c^3+(2*t+c))+j=
        2*c*(8*c^2*(2*t+c)^3+4*c*(2*t+c)^2) := by
      rw [a,b,z1] at pp
      rw [z1]
      unfold z at pp ⊢
      nlinarith only [pp,je]
    apply (Nat.dvd_add_iff_right (Nat.dvd_mul_right (2*c) _)).mpr
    rw [f]
    exact Nat.dvd_mul_right _ _
  have le := Nat.le_of_dvd pj d
  omega


theorem lower_difference (hs : c≤s^6) (big : 12*s^6 ≤ P) (gap : Z+2*c+1 ≤ P) :
    Z^2+40*c*s^6 ≤ P^2 := by
  have d : Z+2*c≤P := by omega
  have e : Z+2*c≤P := d
  nlinarith only [Nat.pow_le_pow_left d 2,Nat.mul_le_mul_right c hs,Nat.mul_le_mul_right c big,
    Nat.mul_le_mul_right P d,Nat.mul_le_mul_right Z e,Nat.mul_le_mul_right (2*c) d,
    Nat.zero_le (c*s^6)]

theorem upper_difference (ha : 0<a) (ss : 64≤s^2) (small : 16*a≤s^2)
    (eq : P^2+(7552*a+44)*s^2 = Z^2+
      (6080*a+20)*s^4 + 4096*a^2*s^2 + 14400*a^2+1200*a+25) :
    P^2 ≤ Z^2+6500*a*s^4 := by
  have hm : 4096*a^2*s^2≤256*a*s^4 := by
    nlinarith only [Nat.mul_le_mul_right (a*s^2) small]
  have ht : 14400*a^2+1200*a+25≤20*a*s^4 := by
    have base : 1024*a ≤ s^4 := by nlinarith only [Nat.mul_le_mul small ss]
    nlinarith only [Nat.mul_le_mul_left a base,Nat.mul_le_mul_left a (show 1≤a from ha),ha]
  nlinarith only [eq,hm,ht,Nat.mul_le_mul_right (s^4) (show 1≤a from ha),
    Nat.zero_le (a*s^4),Nat.zero_le ((7552*a+44)*s^2)]

theorem strict (w : Wedge n r s t u) (g : t+c=u) : s<4*c^2 := by
  by_contra! b
  have cp : 0<c := by have := w.tu;omega
  obtain ⟨R,sq⟩ := w.sq
  obtain ⟨P,pp,big⟩ := w.room g
  have lo := w.lower_even g sq pp
  have cs : c≤s^6 := by
    have h : c≤s := by nlinarith only [b,Nat.mul_le_mul_left c (show 1≤c from cp),cp]
    exact h.trans (Nat.le_self_pow (by decide) s)
  have i := lower_difference cs big lo
  have k := upper_difference (pow_pos cp 4)
    ((show 64≤512^2 by decide).trans (Nat.pow_le_pow_left w.level 2))
    (show 16*c^4≤s^2 by nlinarith only [Nat.pow_le_pow_left b 2])
    (runge_two w.eq g sq pp)
  have m : s^2 ≤ 170*c^3 := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos cp (pow_pos w.sp 4))
    nlinarith only [i,k,Nat.zero_le (c^4*s^4)]
  have h := Nat.pow_le_pow_left m 2
  have j := Nat.pow_le_pow_left b 3
  nlinarith only [h,j,Nat.mul_le_mul_right (s^3) w.level,pow_pos w.sp 3]

theorem fourth_strict (w : Wedge n r s t u) : n < s^4 := by
  obtain ⟨c,g⟩ := Nat.exists_eq_add_of_le w.tu.le
  have a := w.strict g.symm
  have b := w.product g.symm
  apply Nat.lt_of_mul_lt_mul_left (a:=s)
  nlinarith only [b,Nat.mul_lt_mul_of_pos_right a w.np]

theorem square (w : Wedge n r s t u) : r^2 < n := by
  have hi := Nat.pow_lt_pow_left w.gap (show 2 ≠ 0 by decide)
  apply Nat.lt_of_mul_lt_mul_left (a:=n)
  nlinarith only [hi,Nat.mul_lt_mul_of_pos_left w.fourth_strict (pow_pos w.rp 2)]

#print axioms lower_even
#print axioms strict
#print axioms square
end Wedge

variable {m p : ℕ}
theorem Exception.improved (e : Exception p m) :
    512 < m ∧ 2*m^2-p^2 < m ∧ 512^2*(2*m^2-p^2)<m^2 := by
  obtain ⟨s,t,u,w⟩ := e.model
  have b : 512^2*(2*m^2-p^2)<m^2 := by
    nlinarith only [w.gap,Nat.mul_le_mul_left (2*m^2-p^2) (Nat.pow_le_pow_left w.level 2)]
  refine ⟨?_,?_,b⟩
  · by_contra! h
    nlinarith only [b,Nat.pow_le_pow_left h 2,w.rp]
  by_contra! h
  have v := Nat.pow_le_pow_left h 2
  exact (not_lt.mpr v) w.square

end PowerBound
namespace EulerBrick
variable {a b c : ℕ+} {p m : ℕ}

theorem IsPerfectCuboid.precise_prime (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (u : ℕ+) (hu : u = a ∨ u = b ∨ u = c)
    (hp : p.Prime) (ha : normalizedEdge u = p*m) (hm : m < p) :
    512 < m ∧ p = Nat.sqrt (2*m^2) ∧ 0 < 2*m^2-p^2 ∧
    2*m^2-p^2 < m ∧ 512^2*(2*m^2-p^2)<m^2 ∧ (2*m^2-p^2)^27 < 2^40*m^26 := by
  have e := (h.all_edge_prime_alternative hprim u hu hp ha).resolve_left (not_le.mpr hm)
  obtain ⟨mm,b,g⟩ := e.improved
  exact ⟨mm,e.floor,Nat.sub_pos_of_lt e.below,b,g,e.scarcity⟩

end EulerBrick
#print axioms EulerBrick.IsPerfectCuboid.precise_prime
