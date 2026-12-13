import ThirdGap

/-! The third-order bound, uniformly in the orientation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6000000
namespace PowerBound
namespace Wedge
variable {T s v V Y S X : ℕ}

theorem third_order (hs : 4≤s) (tp : 0<T) (sp : 0<S) (big : 4*T^2<X)
    (sv : v^2*T^2=X^2*S^2*s^2)
    (alt : s^2+v^2=V^2+1 ∨ s^2+V^2=v^2+1)
    (delta : X^2 ∣ s^2-1) (mass : X^3 ∣ V)
    (side : X^2 ∣ 2*(s-1) ∨ X^2 ∣ 2*(s+1)) :
    X^6 ≤ 64*T^4*(s+1) + 56*(X^2*S^2)^2 := by
  let Y := X^2*S^2
  let A := X^3*S^3
  have xp : 0<X := by omega
  have ap : 0<A := Nat.mul_pos (pow_pos xp 3) (pow_pos sp 3)
  have ye : A^2=Y^3 := by unfold A Y;ring
  have high : 16*T^4<Y := by
    have h := Nat.pow_lt_pow_left big (show 2 ≠ 0 by decide)
    exact lt_of_lt_of_le (show 16*T^4<X^2 by nlinarith only [h])
      (Nat.le_mul_of_pos_right _ (pow_pos sp 2))
  have tl : T^2≤Y := by have := Nat.pow_le_pow_right tp (show 2≤4 by decide);omega
  have v1 : v^2*T^2=Y*s^2 := sv
  have dd : (X:ℤ)^2 ∣ (s:ℤ)^2-1 := by
    obtain ⟨b,h⟩ := delta
    have h1 : 1≤s^2 := pow_pos (by omega : 0<s) _
    have he : (s:ℤ)^2 = (X:ℤ)^2*b+1 := by exact_mod_cast (show s^2=X^2*b+1 by omega)
    exact ⟨b,by linarith only [he]⟩
  have dx : (X:ℤ)^2 ∣ 2*((s:ℤ)-1) ∨ (X:ℤ)^2 ∣ 2*((s:ℤ)+1) := by
    rcases side with ⟨b,h⟩|⟨b,h⟩
    · have he : 2*(s:ℤ) = (X:ℤ)^2*b+2 := by exact_mod_cast (show 2*s=X^2*b+2 by omega)
      exact Or.inl ⟨b,by linarith only [he]⟩
    exact Or.inr ⟨b,by exact_mod_cast h⟩
  have dy : (X:ℤ)^2 ∣ (Y:ℤ) := by exact_mod_cast (show X^2 ∣ Y from ⟨S^2,rfl⟩)
  have dv : (X:ℤ)^6 ∣ (V:ℤ)^2*T^2 := by
    have e := pow_dvd_pow_of_dvd mass 2
    rw [←pow_mul] at e
    exact_mod_cast (show X^6 ∣ V^2*T^2 from dvd_mul_of_dvd_left e _)
  have aux {Z : ℤ} {P : ℕ} (dz : (X:ℤ)^2 ∣ Z)
      (md : (X:ℤ)^6 ∣ (T:ℤ)^2*((s:ℤ)^2-1)+Z*s^2)
      (pe : (P:ℤ)=8*((T:ℤ)^2)^2-4*Z*T^2+3*Z^2)
      (pp : 0<P) (ne : 8*T^4*s ≠ P) (hi : P ≤ 8*T^4+7*Y^2) :
      X^6 ≤ 64*T^4*(s+1)+56*Y^2 := by
    have a := taylor_sign dd dx dz md
    rw [←pe,←pow_mul] at a
    have c : 0 < (8:ℤ)*T^4*s := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (show 0<8 by decide) (pow_pos tp 4)) (by omega : 0<s)
    have be : (X:ℤ)^6 ≤ 8*(8*(T:ℤ)^4*s+P) :=
      taylor_bound c (by exact_mod_cast pp) (by exact_mod_cast ne) a
    have h : X^6≤8*(8*T^4*s+P) := by exact_mod_cast be
    nlinarith only [h,hi]
  have yy : 4*Y*T^2 ≤ 4*Y^2 := by nlinarith only [Nat.mul_le_mul_left Y tl]
  rcases alt with e|e
  · have f : V^2*T^2+T^2=(T^2+Y)*s^2 := by nlinarith only [v1,congrArg (· * (T^2)) e]
    have f' : (V:ℤ)^2*T^2+(T:ℤ)^2=((T:ℤ)^2+Y)*s^2 := by exact_mod_cast f
    have loose : 4*Y*T^2<8*T^4+3*Y^2 := by
      nlinarith only [Nat.mul_le_mul_left Y (show 2*T^2≤Y by
        have := Nat.pow_le_pow_right tp (show 2≤4 by decide);omega),pow_pos tp 4]
    obtain ⟨P,hP⟩ := Nat.exists_eq_add_of_le loose.le
    refine aux (P:=P) dy ?_ ?_ ?_ ?_ ?_
    · rw [show (T:ℤ)^2*((s:ℤ)^2-1)+(Y:ℤ)*s^2=(V:ℤ)^2*T^2 by nlinarith only [f']]
      exact dv
    · have a : 8*(T:ℤ)^4+3*(Y:ℤ)^2 = 4*(Y:ℤ)*T^2+P := by exact_mod_cast hP
      nlinarith only [a]
    · omega
    · exact fun h => third_plus tp ap high ye f (by omega)
    omega
  have f : V^2*T^2+s^2*T^2=Y*s^2+T^2 := by nlinarith only [v1,congrArg (· * (T^2)) e]
  have f' : (V:ℤ)^2*T^2+(s:ℤ)^2*T^2=(Y:ℤ)*s^2+(T:ℤ)^2 := by exact_mod_cast f
  refine aux (Z:=-(Y:ℤ)) (P:=8*T^4+4*Y*T^2+3*Y^2) (Int.dvd_neg.mpr dy) ?_ ?_ ?_ ?_ ?_
  · rw [show (T:ℤ)^2*((s:ℤ)^2-1)+ -(Y:ℤ)*s^2= -((V:ℤ)^2*T^2) by nlinarith only [f']]
    exact Int.dvd_neg.mpr dv
  · push_cast
    ring
  · have := pow_pos tp 4;omega
  · exact fun h => third_minus tp ap high ye f h
  omega

#print axioms third_order
end Wedge
end PowerBound
