import Orientation

/-! The p-adic second-order bound implies a cofactor exponent 5/9. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 5800000
namespace PowerBound
namespace Wedge
variable {p j k n r m s t u v V S T X w K B : ℕ}

theorem size_estimate (hs : 4≤s) (wp : 0<w) (tp : 0<T)
    (side : s≤K) (sa : s*S=K) (wt : w*T=K) (ve : v=X*w)
    (bound : B^2 ≤ 2*v^2)
    (order : X^4 ≤ 4*X^2*S^2 + 8*(s+1)*T^2) (small : X^2*w<s^2) :
    B^4*T^2 ≤ 56*K^5 := by
  have small' : X^2*S^2 ≤ K*T := by
    apply Nat.le_of_mul_le_mul_left _ wp
    nlinarith only [Nat.mul_le_mul_right (S^2) small.le,congrArg (·^2) sa,congrArg (· * K) wt]
  have b : X^4 ≤ 14*K*T^2 := by
    have h : 8*(s+1)≤10*K := by omega
    have ht : T ≤ T^2 := Nat.le_self_pow (by decide) T
    nlinarith only [order,small',Nat.mul_le_mul_right (T^2) h,Nat.mul_le_mul_left K ht]
  have b1 : B^2*T^2 ≤ 2*X^2*K^2 := by
    have h := Nat.mul_le_mul_right (T^2) bound
    rw [ve] at h
    nlinarith only [h,congrArg (· * (X^2)) (congrArg (·^2) wt)]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos tp 2)
  nlinarith only [Nat.pow_le_pow_left b1 2,Nat.mul_le_mul_right (K^4) b]

theorem oriented_power (hp : p.Prime) (hj : 0<j) (hs : 4≤s) (hk : 0<K)
    (high : 4*K<p^j) (sv : s≤v)
    (sd : s ∣ p^j*K) (vd : v ∣ p^j*K) (full : p^j ∣ V)
    (alt : s^2+v^2=V^2+1 ∨ s^2+V^2=v^2+1) :
    (p^j)^4 ≤ 56*K^5 := by
  have vp : 0<v := by omega
  obtain ⟨ds,bound⟩ := oriented_base hp hj hs hk high sv sd vd full alt
  have side := Nat.le_of_dvd hk ds
  obtain ⟨S,sa⟩ := ds
  have sp : 0<S := by
    by_contra! a
    rw [sa,show S=0 by omega,mul_zero] at hk
    omega
  obtain ⟨X,w,xp,wp,xd,ve,T,wt⟩ := common_part vp vd
  have tp : 0<T := by
    by_contra! a
    rw [wt,show T=0 by omega,mul_zero] at hk
    omega
  obtain ⟨order,small⟩ := oriented_order hp hs xp sp tp side high xd full
    (sa.symm.trans wt) ve alt
  have b := size_estimate hs wp tp side sa.symm wt.symm ve bound order small
  exact le_trans (Nat.le_mul_of_pos_right _ (pow_pos tp 2)) b

theorem power_five_ninths (W : Wedge ((p^j*k)^2) r s t u)
    (hp : p.Prime) (hj : 0<j) : (p^j)^8 ≤ 56*k^10 := by
  have side := W.small_side hp
  have base := W.level.trans side
  have kp : 0<k^2 := by omega
  by_cases low : (p^j)^2 ≤ 4*k^2
  · have h := Nat.pow_le_pow_left low 4
    nlinarith only [h,Nat.mul_le_mul_right (k^8) base,Nat.zero_le (k^8)]
  have high : 4*k^2<p^(j*2) := by rw [pow_mul];omega
  have e : (p^j*k)^2=p^(j*2)*k^2 := by rw [pow_mul,mul_pow]
  have h2 : 0<j*2 := Nat.mul_pos hj (by decide)
  have sd := W.sd
  have td := W.td
  have ud := W.ud
  rw [e] at sd td ud
  suffices d : (p^(j*2))^4 ≤ 56*(k^2)^5 by rw [pow_mul,←pow_mul (p^j),←pow_mul k] at d;exact d
  rcases W.maximum_power hp h2 (by rw [e];exact Nat.dvd_mul_right _ _) with a|a|a
  · have := Nat.le_of_dvd W.sp a
    omega
  · exact oriented_power hp h2 W.sides kp high (W.st.trans W.tu.le) sd ud a (Or.inr W.eq)
  exact oriented_power hp h2 W.sides kp high W.st sd td a (Or.inl W.eq)

#print axioms size_estimate
#print axioms oriented_power
#print axioms power_five_ninths
end Wedge

variable {m p : ℕ}

theorem Exception.sharp (e : Exception p m) (b j : ℕ) (hp : b.Prime) (hj : 0<j)
    (d : b^j ∣ m) : (b^j)^18 ≤ 56*m^10 := by
  obtain ⟨s,t,u,w⟩ := e.model
  obtain ⟨k,hk⟩ := d
  rw [hk] at w ⊢
  have a := Nat.mul_le_mul_left ((b^j)^10) (w.power_five_ninths hp hj)
  rw [mul_pow]
  nlinarith only [a]

end PowerBound
namespace EulerBrick
variable {a b c : ℕ+} {p m : ℕ}

theorem IsPerfectCuboid.cofactor_five_ninths (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (u : ℕ+) (hu : u = a ∨ u = b ∨ u = c)
    (hp : p.Prime) (ha : normalizedEdge u = p*m) (hm : m < p)
    (b j : ℕ) (hb : b.Prime) (hj : 0<j) (d : b^j ∣ m) :
    (b^j)^18 ≤ 56*m^10 := by
  have e := (h.all_edge_prime_alternative hprim u hu hp ha).resolve_left (not_le.mpr hm)
  exact e.sharp b j hb hj d

end EulerBrick
#print axioms EulerBrick.IsPerfectCuboid.cofactor_five_ninths
