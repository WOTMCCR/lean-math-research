import Wedge

/-! An integral Runge estimate at the two branches at infinity.
The explicit degree-five polynomial below is eight times the
polynomial part of the square root. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 5000000

namespace PowerBound
namespace Wedge
variable {n r s t u c a P R Z : ℕ}

theorem diff_sq (e : s^2+t^2=u^2+1) (g : t+c=u) :
    4*c^2*(t*u)+c^4+2*s^2=s^4+1 := by
  subst u
  have f : s^2 = c^2+2*c*t+1 := by nlinarith only [e]
  rw [show s^4=(s^2)^2 by ring,f]
  ring

theorem runge_identity (e : s^2+t^2=u^2+1) (g : t+c=u)
    (sq : R^2+(t*u)^2+s^2*u^2 = (s*t*u)^2+s^2*t^2)
    (pp : P+20*s^3+8*c^4*s = 8*s^5+15*s) :
    P^2+(880*c^4+95)*s^2+128*c^4 =
      (32*c^2*R)^2+64*(c^4)^2+(960*c^4+40)*s^4+64 := by
  have a : R^2+(t*u)^2+s^4 = (s*t*u)^2+s^2 := by
    nlinarith only [sq,congrArg (s^2 * ·) e]
  have m := diff_sq e g
  have b : (4*c^2*(t*u))^2 + 2*(s^4+1)*(c^4+2*s^2)
      = (s^4+1)^2 + (c^4+2*s^2)^2 := by
    nlinarith only [congrArg (·^2) m,congrArg (· * (c^4+2*s^2)) m]
  have f : P^2+2*(8*s^5+15*s)*(20*s^3+8*c^4*s) =
      (8*s^5+15*s)^2+(20*s^3+8*c^4*s)^2 := by
    nlinarith only [congrArg (·^2) pp,congrArg (· * (20*s^3+8*c^4*s)) pp]
  nlinarith only [f,b,congrArg (s^2 * ·) b,congrArg (1024*c^4 * ·) a]

theorem large_polynomial (ha : 0<a) (hs : 64*a < s) :
    ∃ P, P+20*s^3+8*a*s = 8*s^5+15*s ∧ 63*s^5+4 ≤ 8*P := by
  have lo : 65 ≤ s := by omega
  have up : 161*s^3 ≤ s^5 := by
    have h : 161 ≤ s^2 := le_trans (by decide) (Nat.pow_le_pow_left lo 2)
    nlinarith only [Nat.mul_le_mul_right (s^3) h]
  have b := Nat.mul_le_mul_right s hs.le
  have m : s^2 ≤ s^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have eq : 63*s^5+4+8*(20*s^3+8*a*s) ≤ 8*(8*s^5+15*s) := by
    nlinarith only [up,b,m,lo]
  have l : 20*s^3+8*a*s ≤ 8*s^5+15*s := by omega
  obtain ⟨P,hp⟩ := Nat.exists_eq_add_of_le l
  exact ⟨P,by omega,by omega⟩

theorem not_between (ha : 0<a) (hs : 64*a<s)
    (pp : 63*s^5+4≤8*P)
    (eq : P^2+(880*a+95)*s^2+128*a = Z^2+64*a^2+(960*a+40)*s^4+64) :
    False := by
  have lo : 65 ≤ s := by omega
  have lo2 : 3 ≤ s^2 := le_trans (by decide) (Nat.pow_le_pow_left lo 2)
  have lo4 : 2*s ≤ s^4 := by
    have b : 2 ≤ s^3 := le_trans (by decide) (Nat.pow_le_pow_left lo 3)
    nlinarith only [Nat.mul_le_mul_left s b]
  have gap : Z < P := by
    by_contra! lt
    have m : 3*s^2 ≤ s^4 := by nlinarith only [Nat.mul_le_mul_right (s^2) lo2]
    nlinarith only [eq,Nat.pow_le_pow_left lt 2,m,lo2,
      Nat.mul_le_mul_left a lo2,Nat.mul_le_mul_left a m,ha,Nat.zero_le (a^2)]
  have tail : 64*a^2+64 ≤ a*s^4 := by
    nlinarith only [Nat.mul_le_mul_right a hs.le,Nat.mul_le_mul_left a lo4,
      Nat.pow_le_pow_left (show 1 ≤ a from ha) 2]
  have bound : P^2 ≤ Z^2+1001*a*s^4 := by
    nlinarith only [eq,tail,Nat.mul_le_mul_right (s^4) (show 1 ≤ a from ha),
      Nat.zero_le ((880*a+95)*s^2),Nat.zero_le a]
  have near : 2*P ≤ 1001*a*s^4+1 := by
    have gap' : Z+1 ≤ P := gap
    nlinarith only [bound,Nat.mul_le_mul_right Z gap',Nat.mul_le_mul_right P gap']
  nlinarith only [pp,near,Nat.mul_lt_mul_of_pos_right hs (pow_pos (show 0<s by omega) 4),
    Nat.zero_le (a*s^4)]

theorem short_gap (w : Wedge n r s t u) (g : t+c=u) : s ≤ 64*c^4 := by
  by_contra! high
  have cp : 0<c := by have := w.tu;omega
  have ap := pow_pos cp 4
  obtain ⟨R,eq⟩ := w.sq
  obtain ⟨P,pp,b⟩ := large_polynomial ap high
  exact not_between ap high b (runge_identity w.eq g eq pp)

#print axioms runge_identity
#print axioms not_between
#print axioms short_gap
end Wedge
end PowerBound
