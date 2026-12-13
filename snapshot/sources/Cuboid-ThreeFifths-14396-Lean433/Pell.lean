import Comparison

/-! An elementary negative Pell descent. No fundamental unit theorem needed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3500000

namespace PowerBound
variable {u v k s d : ℕ}

theorem pell_descent (hk : 0<k) (hs : 0<s) (eq : u^2+1=(k^2+1)*s^2) :
    k ∣ u ∧ ∃ j, s=2*k*j+1 := by
  induction s using Nat.strong_induction_on generalizing u with
  | h s ih =>
    by_cases m : s=1
    · rw [m] at eq
      have ue : u=k := by
        rcases lt_trichotomy u k with l|e|l
        · have := Nat.pow_lt_pow_left l (show 2 ≠ 0 by decide)
          nlinarith only [this,eq]
        · exact e
        have := Nat.pow_lt_pow_left l (show 2 ≠ 0 by decide)
        nlinarith only [this,eq]
      exact ⟨ue ▸ dvd_refl _,0,by rw [m];ring⟩
    have h2 : 2≤s := by omega
    have lo : k*s < u := by
      by_contra! b
      nlinarith only [eq,Nat.pow_le_pow_left h2 2,Nat.pow_le_pow_left b 2]
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le lo.le
    have vp : 0<v := by omega
    have e : v^2+1+2*k*v*s=s^2 := by rw [hv] at eq;nlinarith only [eq]
    have lt : 2*k*v<s := by
      by_contra! h
      nlinarith only [e,Nat.mul_le_mul_right s h,Nat.zero_le (v^2)]
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le lt.le
    have dp : 0<d := by omega
    have dlt : d<s := by have := Nat.mul_pos (Nat.mul_pos (show 0<2 by decide) hk) vp;omega
    have f : v^2+1=2*k*v*d+d^2 := by rw [hd] at e;nlinarith only [e]
    have v2 : k*d≤v := by
      apply Nat.le_of_mul_le_mul_left _ vp
      nlinarith only [f,Nat.pow_le_pow_left (show 1≤d from dp) 2,Nat.zero_le (v*k*d)]
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le v2
    have pe : w^2+1=(k^2+1)*d^2 := by rw [hw] at f;nlinarith only [f]
    obtain ⟨kw,j,hj⟩ := ih d dlt dp pe
    constructor
    · rw [hv,hw]
      exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_add (Nat.dvd_mul_right _ _) kw)
    exact ⟨v+j,by rw [hd,hj];ring⟩

#print axioms pell_descent
end PowerBound
