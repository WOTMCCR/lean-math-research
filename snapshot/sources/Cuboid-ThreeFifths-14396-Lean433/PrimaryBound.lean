import DualError
import ErrorSplit

/-! An exponent 3/5 for every prime power dividing a normalized edge.
This first step concerns the full prime-power divisor, so gcd(Q,n)=1. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6500000
namespace PowerBound
variable {p q Q n x y z s t H D E A B L S j Z M X : ℕ}
namespace ErrorPair

theorem product_branch (hm : Q*M*s^2 ≤ 2*n^2) (hs : Q*s^2 ≤ 2*n^2)
    (ht : H≤9*s^6) (hx : Q*H*X ≤ 4*n^3)
    (b : Q ≤ H*(M^2+4*X)) : Q^2 ≤ 32*n^3 := by
  have m : Q^3*H*M^2 ≤ 72*n^6 := by
    have a := Nat.mul_le_mul (Nat.pow_le_pow_left hm 2) hs
    have e := Nat.mul_le_mul_left (Q^3*M^2) ht
    nlinarith only [a,e]
  have h : Q^4≤72*n^6+16*Q^2*n^3 := by
    nlinarith only [Nat.mul_le_mul_left (Q^3) b,m,Nat.mul_le_mul_left (Q^2) hx]
  by_contra! bad
  nlinarith only [h,Nat.pow_lt_pow_left bad (show 2 ≠ 0 by decide),
    Nat.mul_lt_mul_of_pos_right bad (by
      by_contra! u
      have z : Q^2=0 := by omega
      omega : 0<Q^2),Nat.zero_le (n^6)]

theorem square_branch (hm : Q*M ≤ 2*n^2) (hh : Q≤2*n*H) (hx : Q*H*X ≤ 4*n^3)
    (b : Q^2 ≤ 4*n^2*(M^2+4*X)) : Q^2 ≤ 32*n^3 := by
  have m : Q^2*X≤8*n^4 := by
    nlinarith only [Nat.mul_le_mul_right (Q*X) hh,Nat.mul_le_mul_left (2*n) hx]
  have t : Q^4≤144*n^6 := by
    nlinarith only [Nat.mul_le_mul_left (Q^2) b,Nat.mul_le_mul_left (n^2) (Nat.pow_le_pow_left hm 2),
      Nat.mul_le_mul_left (n^2) m]
  by_contra! bad
  nlinarith only [t,Nat.pow_lt_pow_left bad (show 2 ≠ 0 by decide),Nat.zero_le (n^6)]

#print axioms product_branch
#print axioms square_branch
end ErrorPair
namespace Data
variable (F : Data Q n A B D E s t H S) (K : Wide p q Q n)
include F K

theorem three_fifths (cop : Q.Coprime n) : Q^2 ≤ 32*n^3 := by
  obtain ⟨Z,L,M,X,C,rs,rl,hx,eq⟩ := F.expanded K
  have mp : 0<M := by
    by_contra! b
    have h := F.sp
    rw [rs,show M=0 by omega,mul_zero] at h
    omega
  have le : Q≤S := by rw [rs];exact Nat.le_mul_of_pos_right _ mp
  have h1 : Q*H*X ≤ 4*n^3 := by
    nlinarith only [Nat.mul_le_mul (F.squeeze K) C.le,congrArg (· * H) hx]
  rcases F.alt with alt|alt
  · nlinarith only [Nat.mul_le_mul_left Q C.hard,
      Nat.mul_le_mul_right (2*n*H) (le.trans alt),Nat.mul_le_mul_left (4*n) (F.squeeze K),
      Nat.zero_le (n^3)]
  have hm : Q*M*s^2≤2*n^2 := by
    nlinarith only [Nat.mul_le_mul_right (s^2) (show Q*M ≤ 2*A^2 from rs ▸ alt),congrArg (·^2) F.sa]
  have hs : Q*s^2 ≤ 2*n^2 := by
    nlinarith only [Nat.mul_le_mul_right (s^2) (le.trans alt),congrArg (·^2) F.sa]
  rcases C.refined K.square with lo|lo|high
  · omega
  · nlinarith only [Nat.mul_le_mul_left Q lo,Nat.mul_le_mul_left (16*n) hs]
  have dd : Q ∣ D^2*L := ⟨X,hx⟩
  rcases ErrorPair.outside K cop rl C.lp C.hp C.div dd eq with a|a|a
  · exact a
  · exact ErrorPair.product_branch hm hs high h1 a
  exact ErrorPair.square_branch (rs ▸ F.sm) C.hard h1 a

#print axioms three_fifths
end Data
end PowerBound
