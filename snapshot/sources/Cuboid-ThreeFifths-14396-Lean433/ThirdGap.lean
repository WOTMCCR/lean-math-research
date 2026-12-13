import Taylor

/-! An exact third-order cancellation would put a square strictly
between successive squares. The estimate is insensitive to orientation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6000000
namespace PowerBound
namespace Wedge
variable {T s V Y A Z J L : ℕ}

theorem no_third_square (ap : 0<A) (tp : 0<T)
    (sz : 90*T^4 ≤ J) (h : Z^2=(J^2+135*T^4)*A^2) : False := by
  obtain ⟨a,ha⟩ := square_quotient ap h
  have v : J<a := by
    by_contra! b
    have := Nat.pow_le_pow_left b 2
    have := pow_pos tp 4
    omega
  have m := Nat.pow_le_pow_left (show J+1≤a from v) 2
  nlinarith only [m,ha,sz,Nat.zero_le (T^4)]

theorem third_plus (tp : 0<T) (ap : 0<A) (big : 16*T^4<Y)
    (e : A^2=Y^3) (f : V^2*T^2+T^2=(T^2+Y)*s^2)
    (g : 8*T^4*s+4*Y*T^2=8*T^4+3*Y^2) : False := by
  have tl : T^2≤T^4 := Nat.pow_le_pow_right tp (by decide)
  obtain ⟨J,je⟩ := Nat.exists_eq_add_of_le (show 5*T^2≤6*Y by omega)
  have b : 90*T^4≤J := by omega
  apply no_third_square ap tp b (Z:=16*T^5*V)
  have q : (8*T^4*s)^2 + 2*(8*T^4+3*Y^2)*(4*Y*T^2) = (8*T^4+3*Y^2)^2+(4*Y*T^2)^2 := by
    nlinarith only [congrArg (·^2) g,congrArg (· * (4*Y*T^2)) g]
  have j : J^2+60*Y*T^2=36*Y^2+25*T^4 := by
    nlinarith only [congrArg (·^2) je,congrArg (· * (T^2)) je]
  rw [e]
  nlinarith only [congrArg (· * (T^8)) f,congrArg (· * (T^2+Y)) q,congrArg (· * (Y^3)) j]

theorem third_minus (tp : 0<T) (ap : 0<A) (big : 16*T^4<Y)
    (e : A^2=Y^3) (f : V^2*T^2+s^2*T^2=Y*s^2+T^2)
    (g : 8*T^4*s=8*T^4+4*Y*T^2+3*Y^2) : False := by
  have b : 90*T^4≤6*Y+5*T^2 := by omega
  apply no_third_square ap tp b (Z:=16*T^5*V)
  rw [e]
  have h := congrArg (·^2) g
  nlinarith only [congrArg (· * (T^8)) f,congrArg (· * (T^2)) h,congrArg (· * Y) h]

#print axioms no_third_square
#print axioms third_plus
#print axioms third_minus
end Wedge
end PowerBound
