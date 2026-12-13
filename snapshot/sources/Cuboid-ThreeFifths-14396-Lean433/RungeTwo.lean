import Ninth

/-! One more term of the Runge expansion. Rather than estimate the
remainder in real numbers, scale by 2s and compare integer squares. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 5000000

namespace PowerBound
namespace Wedge
variable {n r s t u c a P R Z : ℕ}

theorem runge_two (e : s^2+t^2=u^2+1) (g : t+c=u)
    (sq : R^2+(t*u)^2+s^2*u^2 = (s*t*u)^2+s^2*t^2)
    (pp : P + 40*s^4 + 16*c^4*s^2 + 120*c^4 + 5 = 16*s^6 + 30*s^2) :
    P^2+(7552*c^4+44)*s^2 = (64*c^2*s*R)^2 +
      (6080*c^4+20)*s^4 + 4096*(c^4)^2*s^2 + 14400*(c^4)^2+1200*c^4+25 := by
  have a : R^2+(t*u)^2+s^4 = (s*t*u)^2+s^2 := by
    nlinarith only [sq,congrArg (s^2 * ·) e]
  have m := diff_sq e g
  have b : (4*c^2*(t*u))^2 + 2*(s^4+1)*(c^4+2*s^2)
      = (s^4+1)^2 + (c^4+2*s^2)^2 := by
    nlinarith only [congrArg (·^2) m,congrArg (· * (c^4+2*s^2)) m]
  let B := 40*s^4 + 16*c^4*s^2 + 120*c^4 + 5
  have f : P^2+2*(16*s^6+30*s^2)*B =
      (16*s^6+30*s^2)^2+B^2 := by
    have v := congrArg (· * B) pp
    unfold B at *
    nlinarith only [congrArg (·^2) pp,v]
  unfold B at f
  nlinarith only [f,congrArg (s^2 * ·) b,congrArg (s^4 * ·) b,
    congrArg (4096*c^4*s^2 * ·) a]

theorem scale_room (ha : 0<a) (hs : 196*a ≤ s^2) :
    ∃ P, P + 40*s^4 + 16*a*s^2 + 120*a + 5 = 16*s^6 + 30*s^2 := by
  have i : s^2 ≤ s^4 := by
    have : 1 ≤ s^2 := by omega
    nlinarith only [Nat.mul_le_mul_left (s^2) this]
  have j : 196*s^4 ≤ s^6 := by
    nlinarith only [Nat.mul_le_mul_right (s^4) (show 196 ≤ s^2 by omega)]
  have v : 40*s^4 + 16*a*s^2 + 120*a+5 ≤ 16*s^6+30*s^2 := by
    nlinarith only [i,j,hs,ha,Nat.mul_le_mul_right (s^2) hs,Nat.zero_le (s^2)]
  obtain ⟨P,hp⟩ := Nat.exists_eq_add_of_le v
  exact ⟨P,by omega⟩

theorem too_close (ha : 0<a) (hs : 196*a ≤ s^2)
    (pp : P+40*s^4+16*a*s^2+120*a+5=16*s^6+30*s^2)
    (eq : P^2+(7552*a+44)*s^2 = Z^2 +
      (6080*a+20)*s^4 + 4096*a^2*s^2 + 14400*a^2+1200*a+25) : False := by
  have i : 2*s^2 ≤ s^4 := by
    have : 2 ≤ s^2 := by omega
    nlinarith only [Nat.mul_le_mul_left (s^2) this]
  have gap : Z < P := by
    by_contra! b
    nlinarith only [eq,Nat.pow_le_pow_left b 2,i,Nat.mul_le_mul_left a i,
      Nat.mul_le_mul_right (s^2) (show 1 ≤ a from ha),Nat.zero_le (a^2*s^2),
      Nat.zero_le (a^2),ha,Nat.zero_le (s^2)]
  have g1 : Z+1 ≤ P := gap
  have d : 32*s^6 + 7520*a*s^2 + 104*s^2 ≤
      (6080*a+100)*s^4 + 4096*a^2*s^2 + 14400*a^2+1440*a+36 := by
    nlinarith only [pp,eq,Nat.mul_le_mul_right P g1,Nat.mul_le_mul_right Z g1]
  have small : 14400*a^2+1440*a+36≤a*s^4 := by
    have e : (196*a)^2 ≤ (s^2)^2 := Nat.pow_le_pow_left hs 2
    nlinarith only [e,Nat.mul_le_mul_right (s^4) (show 1 ≤ a from ha),
      Nat.mul_le_mul_right a (show 1 ≤ a from ha),ha]
  have medium : 4096*a^2*s^2 ≤21*a*s^4 := by
    nlinarith only [Nat.mul_le_mul_right (a*s^2) hs,Nat.zero_le (a^2*s^2)]
  have big := Nat.mul_le_mul_right (s^4) hs
  have pos : 0<s^4 := by
    by_contra! he
    have base : s ≠ 0 := by intro e;rw [e] at hs;norm_num at hs;omega
    exact (ne_of_gt (pow_pos (Nat.pos_of_ne_zero base) 4)) (by omega)
  nlinarith only [small,medium,big,d,Nat.mul_le_mul_right (s^4) (show 1 ≤ a from ha),
    pos,Nat.zero_le (s^2),Nat.zero_le (a*s^2)]

theorem shorter_gap (w : Wedge n r s t u) (g : t+c=u) : s < 14*c^2 := by
  by_contra! b
  have cp : 0<c := by have := w.tu;omega
  have ap := pow_pos cp 4
  have b' : 196*c^4≤s^2 := by nlinarith only [Nat.pow_le_pow_left b 2]
  obtain ⟨P,pp⟩ := scale_room ap b'
  obtain ⟨R,eq⟩ := w.sq
  exact too_close ap b' pp (runge_two w.eq g eq pp)

theorem fourth (w : Wedge n r s t u) : 2*n < 7*s^4 := by
  obtain ⟨c,g⟩ := Nat.exists_eq_add_of_le w.tu.le
  have a := w.shorter_gap g.symm
  have b := w.product g.symm
  apply Nat.lt_of_mul_lt_mul_left (a:=s)
  nlinarith only [b,Nat.mul_lt_mul_of_pos_right a w.np]

theorem interval (w : Wedge n r s t u) : 2*r^2 < 7*n := by
  have hi := Nat.pow_lt_pow_left w.gap (show 2 ≠ 0 by decide)
  apply Nat.lt_of_mul_lt_mul_left (a:=n)
  nlinarith only [hi,Nat.mul_lt_mul_of_pos_left w.fourth (pow_pos w.rp 2)]

#print axioms runge_two
#print axioms shorter_gap
#print axioms interval
end Wedge
end PowerBound
