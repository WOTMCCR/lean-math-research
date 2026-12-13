import ThirdOrder

/-! The secondary triangle has a small rational error term.
Differences of squares yield a second, independent spacing constraint. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6500000
namespace PowerBound
namespace Wedge
variable {v V w d H K X T S s : ℕ}

def Drift (v V X d s S T H : ℕ) : Prop :=
  (V=v+X*d ∧ s*T=2*X^2*d*S+H ∧ s*H=T*(X^2*d^2+1)) ∨
  (v=V+X*d ∧ s*T+H=2*X^2*d*S ∧ s*H+T=T*X^2*d^2)

theorem make_drift (hs : 4≤s) (tp : 0<T) (xp : 4*T^2<X)
    (ve : v=X*w) (bs : s*S=w*T) (dv : X ∣ V)
    (alt : s^2+v^2=V^2+1 ∨ s^2+V^2=v^2+1) :
    ∃ d H, 0<d ∧ 0<H ∧ X^2*d*w<s^2 ∧ Drift v V X d s S T H := by
  have hp : 1<s^2 := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left hs 2)
  have xp' : 1<X := by have := pow_pos tp 2;omega
  have xd : X ∣ v := ⟨w,ve⟩
  have sp : 0<s := by omega
  have vt : v*T=X*s*S := by rw [ve,mul_assoc,←bs];ring
  rcases alt with e|e
  · have low : v<V := by
      by_contra! b
      have := Nat.pow_le_pow_left b 2
      omega
    obtain ⟨d,h⟩ := Nat.dvd_sub dv xd
    have dp : 0<d := by
      by_contra! z
      rw [show d=0 by omega,mul_zero] at h
      omega
    have f : V=v+X*d := by omega
    have b : X^2*d*w<s^2 := by
      rw [f,ve] at e
      nlinarith only [e,Nat.zero_le (X^2*d*w),Nat.zero_le (X^2*d^2)]
    have g : s*(s*T)=s*(2*X^2*d*S)+T*(X^2*d^2+1) := by
      rw [f] at e
      nlinarith only [congrArg (· * T) e,congrArg (· * (X*d)) vt]
    have strict : 2*X^2*d*S<s*T := by
      apply Nat.lt_of_mul_lt_mul_left (a:=s)
      have := Nat.mul_pos tp (show 0<X^2*d^2+1 by omega)
      omega
    obtain ⟨H,m⟩ := Nat.exists_eq_add_of_le strict.le
    exact ⟨d,H,dp,by omega,b,Or.inl ⟨f,m,by rw [m,mul_add] at g;omega⟩⟩
  have low : V<v := by
    by_contra! b
    have := Nat.pow_le_pow_left b 2
    omega
  obtain ⟨d,h⟩ := Nat.dvd_sub xd dv
  have dp : 0<d := by
    by_contra! z
    rw [show d=0 by omega,mul_zero] at h
    omega
  have f : v=V+X*d := by omega
  have b : X^2*d*w<s^2 := by
    rw [f] at e
    nlinarith only [e,congrArg (· * (X*d)) ve,congrArg (· * (X*d)) f,Nat.zero_le (X*d*V)]
  have g : s*(s*T)+T*(X^2*d^2)=s*(2*X^2*d*S)+T := by
    rw [f] at e vt
    nlinarith only [congrArg (· * T) e,congrArg (· * (X*d)) vt]
  have strict : s*T<2*X^2*d*S := by
    apply Nat.lt_of_mul_lt_mul_left (a:=s)
    have m : 1<X^2*d^2 :=
      lt_of_lt_of_le (lt_of_lt_of_le xp' (Nat.le_self_pow (by decide) X))
        (Nat.le_mul_of_pos_right _ (pow_pos dp 2))
    have := Nat.mul_lt_mul_of_pos_left m tp
    rw [mul_one] at this
    omega
  obtain ⟨H,m⟩ := Nat.exists_eq_add_of_le strict.le
  exact ⟨d,H,dp,by omega,b,Or.inr ⟨f,m.symm,by rw [m,mul_add] at g;rw [mul_assoc T];omega⟩⟩

theorem drift_aux (dr : Drift v V X d s S T H) (dp : 0<d)
    (xp : 4*T^2<X) (wp : 0<w) (sp : 0<S)
    (sa : s*S=K) (wt : w*T=K) (small : X^2*d*w<s^2) :
    X^2*d*S^2 ≤ K*T ∧ S*H ≤ 2*T^2*d ∧
    (2*X^2*d*S*H+H^2=X^2*d^2*T^2+T^2 ∨
     2*X^2*d*S*H+T^2=X^2*d^2*T^2+H^2) := by
  have gp : 0<X^2*d := Nat.mul_pos (pow_pos (show 0<X by omega) 2) dp
  have low : X^2*d*S^2 ≤ K*T := by
    apply Nat.le_of_mul_le_mul_left _ wp
    nlinarith only [Nat.mul_le_mul_right (S^2) small.le,congrArg (·^2) sa,congrArg (· * K) wt]
  have st : X^2*d*S ≤ s*T := by
    apply Nat.le_of_mul_le_mul_left _ sp
    nlinarith only [low,congrArg (· * T) sa]
  have aux (b : s*H ≤ T*(X^2*d^2+1)) : S*H ≤ 2*T^2*d := by
    apply Nat.le_of_mul_le_mul_left _ gp
    have l : 1≤X^2*d^2 := Nat.mul_pos (pow_pos (show 0<X by omega) 2) (pow_pos dp 2)
    nlinarith only [Nat.mul_le_mul_right H st,Nat.mul_le_mul_right T b,
      Nat.mul_le_mul_left (T^2) l]
  refine ⟨low,?_⟩
  rcases dr with ⟨_,a,b⟩|⟨_,a,b⟩
  · exact ⟨aux b.le,Or.inl (by nlinarith only [congrArg (· * H) a,congrArg (· * T) b])⟩
  exact ⟨aux (by nlinarith only [b,Nat.zero_le T]),
    Or.inr (by nlinarith only [congrArg (· * H) a,congrArg (· * T) b])⟩

#print axioms make_drift
#print axioms drift_aux
end Wedge
end PowerBound
