import Cofactor

/-! Common prime-power part of the two large denominators.
We treat even primes too: 2(s±1), not s±1, is the uniform modulus.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4200000
namespace PowerBound
namespace Wedge
variable {p j v w h a b x k m n s t u A B S T X V : ℕ}

theorem common_part (vp : 0<v) (vd : v ∣ B*k) :
    ∃ X w, 0<X ∧ 0<w ∧ X ∣ B ∧ v=X*w ∧ w ∣ k := by
  obtain ⟨w,a,cp,ve,be⟩ := Nat.exists_coprime v B
  let X := v.gcd B
  have xp : 0<X := Nat.gcd_pos_of_pos_left _ vp
  have vv : v=X*w := ve.trans (mul_comm _ _)
  have bb : B=X*a := be.trans (mul_comm _ _)
  have wp : 0<w := by
    by_contra! bad
    rw [vv,show w=0 by omega,mul_zero] at vp
    omega
  refine ⟨X,w,xp,wp,⟨a,bb⟩,vv,cp.dvd_of_dvd_mul_left ?_⟩
  rw [vv,bb,mul_assoc] at vd
  exact Nat.dvd_of_mul_dvd_mul_left xp vd

theorem signed_dvd (hp : p.Prime) (h2 : a.gcd b ∣ 2)
    (h : p^j ∣ a*b) : p^j ∣ 2*a ∨ p^j ∣ 2*b := by
  obtain ⟨r,s,cp,eq1,eq2⟩ := Nat.exists_coprime a b
  let g := a.gcd b
  by_cases pr : p ∣ r
  · have ps : ¬p ∣ s := by
      intro k
      have d := Nat.dvd_gcd pr k
      rw [cp.gcd_eq_one] at d
      exact hp.not_dvd_one d
    have f := (hp.coprime_pow_of_not_dvd (m:=j) ps).symm
    have h' : p^j ∣ g*a*s := by
      rw [eq2] at h
      exact (show a*(s*g)=g*a*s by ring) ▸ h
    exact Or.inl (dvd_trans (f.dvd_of_dvd_mul_right h') (mul_dvd_mul_right h2 _))
  have f : (p^j).Coprime r := (hp.coprime_pow_of_not_dvd pr).symm
  have h' : p^j ∣ r*(g*b) := by rw [eq1,mul_assoc] at h;exact h
  exact Or.inr (dvd_trans (f.dvd_of_dvd_mul_left h') (mul_dvd_mul_right h2 _))

theorem near_sign (hp : p.Prime) (hs : 1<s) (h : p^j ∣ s^2-1) :
    p^j ∣ 2*(s-1) ∨ p^j ∣ 2*(s+1) := by
  have g : (s-1).gcd (s+1) ∣ 2 := by
    have d := Nat.dvd_sub (Nat.gcd_dvd_right (s-1) (s+1)) (Nat.gcd_dvd_left (s-1) (s+1))
    rw [show s+1-(s-1)=2 by omega] at d
    exact d
  have g1 : 1≤s^2 := pow_pos (show 0<s by omega) 2
  have he : s^2-1=(s-1)*(s+1) := by
    nlinarith only [Nat.sub_add_cancel hs.le,congrArg (· *s) (Nat.sub_add_cancel hs.le),
      Nat.sub_add_cancel g1]
  rw [he] at h
  exact signed_dvd hp g h

theorem twice_power (hp : p.Prime) (xd : X ∣ p^j) (lt : X^2 ≤ p^j) :
    X^2 ∣ p^j := by
  obtain ⟨e,_,ee⟩ := (Nat.dvd_prime_pow hp).mp xd
  rw [ee,←pow_mul] at lt ⊢
  exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.one_lt).mp lt)

theorem square_quotient (sp : 0<s) (eq : v^2 = a*s^2) : ∃ f, a=f^2 := by
  have h : s^2 ∣ v^2 := ⟨a,eq.trans (mul_comm _ _)⟩
  obtain ⟨f,hf⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp h
  refine ⟨f, Nat.eq_of_mul_eq_mul_left (pow_pos sp 2) ?_⟩
  rw [hf,mul_pow] at eq
  exact (mul_comm _ _).trans eq.symm

theorem no_gap_three (hs : 1<a) (eq : b^2 = a^2+3) : False := by
  have lt : a<b := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have h := Nat.pow_le_pow_left (show a+1≤b from lt) 2
  nlinarith only [h,eq,hs]

#print axioms common_part
#print axioms near_sign
#print axioms twice_power
#print axioms square_quotient
end Wedge
end PowerBound
