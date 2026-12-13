import Drift

/-! The diagonal error case enforces an extra prime-power divisibility;
the off-diagonal case is controlled by a spacing bound. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6700000
namespace PowerBound
namespace Wedge
variable {v V w d H K X T S s m n a b D : ℕ}

theorem diagonal (dr : Drift v V X d s S T T)
    (tp : 0<T) (xp : 0<X) (dp : 0<d) (vt : v*T=X*s*S) :
    2*S=d*T ∧ (2*V=X^3*d^3+3*X*d ∨ 2*V+3*X*d=X^3*d^3) := by
  have gp := Nat.mul_pos (pow_pos xp 2) dp
  rcases dr with ⟨ve,a,b⟩|⟨ve,a,b⟩
  · have st : s=X^2*d^2+1 := by
      apply Nat.eq_of_mul_eq_mul_left tp
      nlinarith only [b]
    have e : 2*S=d*T := by
      apply Nat.eq_of_mul_eq_mul_left gp
      nlinarith only [a,congrArg (· * T) st]
    refine ⟨e,Or.inl (Nat.eq_of_mul_eq_mul_left tp ?_)⟩
    nlinarith only [vt,congrArg (· * (X*s)) e,congrArg (· * (X*d*T)) st,congrArg (· * T) ve]
  have st : s+1=X^2*d^2 := by
    apply Nat.eq_of_mul_eq_mul_left tp
    nlinarith only [b]
  have e : 2*S=d*T := by
    apply Nat.eq_of_mul_eq_mul_left gp
    nlinarith only [a,congrArg (· * T) st]
  refine ⟨e,Or.inr (Nat.eq_of_mul_eq_mul_left tp ?_)⟩
  nlinarith only [vt,congrArg (· * (X*s)) e,congrArg (· * (X*d*T)) st,congrArg (· * T) ve]

theorem diagonal_bound (tp : 0<T) (xp : 0<X) (dp : 0<d)
    (low : X^2*d*S^2 ≤ K*T) (mass : X^3 ∣ V)
    (e : 2*S=d*T) (eq : 2*V=X^3*d^3+3*X*d ∨ 2*V+3*X*d=X^3*d^3) :
    X^6 ≤ 108*K := by
  have h : X^3 ∣ 3*X*d := by
    have a : X^3 ∣ 2*V := dvd_mul_of_dvd_right mass _
    have b : X^3 ∣ X^3*d^3 := Nat.dvd_mul_right _ _
    rcases eq with z|z
    · exact (Nat.dvd_add_iff_right b).mpr (z ▸ a)
    exact (Nat.dvd_add_iff_right a).mpr (z.symm ▸ b)
  have hd : X^2 ∣ 3*d := by
    apply Nat.dvd_of_mul_dvd_mul_left xp
    rw [show X*X^2=X^3 by ring,show X*(3*d)=3*X*d by ring]
    exact h
  have step : X^2 ≤ 3*d := Nat.le_of_dvd (by omega) hd
  have bound : X^2*d^3*T ≤ 4*K := by
    apply Nat.le_of_mul_le_mul_left _ tp
    nlinarith only [low,congrArg (· * (X^2*d)) (congrArg (·^2) e)]
  have h1 := (Nat.le_mul_of_pos_right _ tp).trans bound
  have h2 := Nat.mul_le_mul_left (X^2) (Nat.pow_le_pow_left step 3)
  have result : X^8≤108*K := by nlinarith only [h1,h2]
  exact (Nat.pow_le_pow_right xp (show 6≤8 by decide)).trans result

theorem closer (dm : D ∣ m) (dn : D ∣ n) (eq : m+a=n+b) (ne : a ≠ b) :
    D≤a ∨ D≤b := by
  rcases lt_or_gt_of_ne ne with i|i
  · have h : D ∣ b-a := by rw [show b-a=m-n by omega];exact Nat.dvd_sub dm dn
    exact Or.inr ((Nat.le_of_dvd (by omega : 0<b-a) h).trans (by omega))
  have h : D ∣ a-b := by rw [show a-b=n-m by omega];exact Nat.dvd_sub dn dm
  exact Or.inl ((Nat.le_of_dvd (by omega : 0<a-b) h).trans (by omega))

theorem off_diagonal (xp : 4*T^2<X) (dp : 0<d) (ne : H≠T)
    (low : X^2*d*S^2 ≤ K*T) (bound : S*H≤2*T^2*d)
    (eq : 2*X^2*d*S*H+H^2=X^2*d^2*T^2+T^2 ∨
          2*X^2*d*S*H+T^2=X^2*d^2*T^2+H^2) :
    (X^2*S^2)^2 ≤ 4*K*T^5 := by
  have gt : T^2<X^2*d := lt_of_lt_of_le (show T^2<X by omega)
    ((Nat.le_self_pow (by decide) X).trans (Nat.le_mul_of_pos_right _ dp))
  have n : H^2 ≠ T^2 := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ne_of_lt (Nat.pow_lt_pow_left h (by decide))
    exact ne_of_gt (Nat.pow_lt_pow_left h (by decide))
  have a : X^2*d ∣ 2*X^2*d*S*H := ⟨2*S*H,by ring⟩
  have b : X^2*d ∣ X^2*d^2*T^2 := ⟨d*T^2,by ring⟩
  have g : X^2*d≤H^2 := by
    rcases eq with e|e
    · exact (closer a b e n).resolve_right (not_le.mpr gt)
    exact (closer a b e n.symm).resolve_left (not_le.mpr gt)
  have h : X^2*S^2 ≤ 4*T^4*d := by
    apply Nat.le_of_mul_le_mul_left _ dp
    nlinarith only [Nat.mul_le_mul_right (S^2) g,Nat.pow_le_pow_left bound 2]
  nlinarith only [Nat.mul_le_mul_left (X^2*S^2) h,Nat.mul_le_mul_right (T^4) low]

#print axioms diagonal
#print axioms diagonal_bound
#print axioms off_diagonal
end Wedge
end PowerBound
