import PrimeLink

/-! A second-order congruence. X² divides s²−1 and the larger p-part
is divisible by X². Reduce a scaled quadratic identity modulo X⁴.
A possible exact cancellation would give two large squares differing by three. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 5500000
namespace PowerBound
namespace Wedge
variable {a b d m n s t u v V S T X w : ℕ}

theorem no_cancellation (hs : 4≤s)
    (h : (s^2+t^2=u^2+1 ∧ t^2=2*(s+1)*s^2) ∨
          (s^2+t^2=u^2+1 ∧ u^2=2*(s-1)*s^2)) : False := by
  have sp : 0<s := by omega
  have aux {a b : ℕ} (ha : 3≤a^2) (hb : b^2=a^2+3) : False := by
    have h1 : 1<a := by
      by_contra! low
      have h2 := Nat.pow_le_pow_left low 2
      exact (by decide : ¬(3:ℕ)≤1^2) (ha.trans h2)
    exact no_gap_three h1 hb
  rcases h with ⟨eq,et⟩|⟨eq,eu⟩
  · have f : u^2=(2*s-1)*(s+1)^2 := by
      have e := Nat.sub_add_cancel (show 1≤2*s by omega)
      nlinarith only [eq,et,congrArg (· * (s+1)^2) e]
    obtain ⟨a,ha⟩ := square_quotient (by omega : 0<s+1) f
    obtain ⟨b,hb⟩ := square_quotient sp et
    exact aux (a:=a) (b:=b) (by omega) (by omega)
  have f : t^2=(2*s+1)*(s-1)^2 := by
    have e := Nat.sub_add_cancel (show 1≤s by omega)
    rw [←e] at eq eu ⊢
    rw [Nat.add_sub_cancel] at eu ⊢
    nlinarith only [eq,eu]
  obtain ⟨a,ha⟩ := square_quotient sp eu
  obtain ⟨b,hb⟩ := square_quotient (by omega : 0<s-1) f
  exact aux (a:=a) (b:=b) (by omega) (by omega)

theorem div_clash (dm : d ∣ m) (dn : d ∣ n) (eq : m+a=n+b) (ne : a ≠ b) : d≤a+b := by
  rcases lt_or_gt_of_ne ne with i|i
  · have h : d ∣ b-a := by rw [show b-a=m-n by omega];exact Nat.dvd_sub dm dn
    have := Nat.le_of_dvd (by omega : 0<b-a) h
    omega
  have h : d ∣ a-b := by rw [show a-b=n-m by omega];exact Nat.dvd_sub dn dm
  have := Nat.le_of_dvd (by omega : 0<a-b) h
  omega

theorem second_order (hs : 4≤s) (tp : 0<T) (xp : 0<X) (sp : 0<S)
    (base : s*S=w*T) (ve : v=X*w)
    (alt : s^2+v^2=V^2+1 ∨ s^2+V^2=v^2+1)
    (delta : X^2 ∣ s^2-1) (mass : X^2 ∣ V)
    (side : X^2 ∣ 2*(s-1) ∨ X^2 ∣ 2*(s+1)) :
    X^4 ≤ 4*X^2*S^2 + 8*(s+1)*T^2 := by
  have sv : v^2*T^2=X^2*S^2*s^2 := by
    rw [ve,mul_pow,mul_assoc,←mul_pow,←base];ring
  obtain ⟨j,hj⟩ := delta
  have st : 1≤s^2 := pow_pos (by omega : 0<s) _
  have h : s^2=1+X^2*j := by rw [←hj];omega
  have dv : X^4 ∣ 4*V^2*T^2 := by
    have de := pow_dvd_pow_of_dvd mass 2
    rw [←pow_mul] at de
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right de _) _
  have dg : X^4 ∣ 4*X^4*S^2*j :=
    ⟨4*S^2*j,by ring⟩
  have sg : 4*v^2*T^2=4*X^4*S^2*j+4*X^2*S^2 := by
    rw [mul_assoc 4 (v^2),sv,h];ring
  have dp : 0<4*X^2*S^2 := by exact Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos xp 2)) (pow_pos sp 2)
  have dd {z} (f : X^2 ∣ 2*z) : X^4 ∣ 4*z^2*T^2 := by
    have ef := pow_dvd_pow_of_dvd f 2
    rw [←pow_mul,mul_pow] at ef
    exact dvd_mul_of_dvd_left ef _
  have nonzero {z} (e : 4*X^2*S^2=8*z*T^2) : v^2=2*z*s^2 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos tp 2)
    nlinarith only [sv,congrArg (· * s^2) e]
  rcases side with left|right
  · let z := s-1
    have zz : s=z+1 := by unfold z;omega
    have zs : s^2=z^2+2*z+1 := by rw [zz];ring
    have dz : X^4 ∣ 4*z^2*T^2 := dd left
    have bound : 8*z*T^2≤8*(s+1)*T^2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    rcases alt with e|e
    · have f : 4*V^2*T^2+0=4*X^4*S^2*j+4*z^2*T^2+(4*X^2*S^2+8*z*T^2) := by
        nlinarith only [sg,congrArg (· * T^2) e,congrArg (· * T^2) zs]
      have := div_clash dv (Nat.dvd_add dg dz) f (by omega)
      omega
    have f : 4*V^2*T^2+4*z^2*T^2+8*z*T^2=4*X^4*S^2*j+4*X^2*S^2 := by
      nlinarith only [sg,congrArg (· * T^2) e,congrArg (· * T^2) zs]
    have cl := div_clash (Nat.dvd_add dv dz) dg f
      (fun eq => no_cancellation hs (Or.inr ⟨e,nonzero eq.symm⟩))
    omega
  have dz := dd right
  have zs : s^2+2*(s+1)=(s+1)^2+1 := by ring
  rcases alt with e|e
  · have f : 4*V^2*T^2+8*(s+1)*T^2=4*X^4*S^2*j+4*(s+1)^2*T^2+4*X^2*S^2 := by
      nlinarith only [sg,congrArg (· * T^2) e,congrArg (· * T^2) zs]
    have cl := div_clash dv (Nat.dvd_add dg dz) f
      (fun eq => no_cancellation hs (Or.inl ⟨e,nonzero eq.symm⟩))
    omega
  have f : 4*V^2*T^2+4*(s+1)^2*T^2+0=4*X^4*S^2*j+(4*X^2*S^2+8*(s+1)*T^2) := by
    nlinarith only [sg,congrArg (· * T^2) e,congrArg (· * T^2) zs]
  have := div_clash (Nat.dvd_add dv dz) dg f (by omega)
  omega

#print axioms no_cancellation
#print axioms second_order
end Wedge
end PowerBound
