import DriftEqual

/-! For an exceptional edge N = p m, every prime power B dividing m
satisfies B²⁶ ≤ 4096 m¹⁴. No maximality of the exponent is assumed. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 7000000
namespace PowerBound
namespace Wedge
variable {p j k n r m s t u v V S T X w K B : ℕ}

theorem reduced_six (hp : p.Prime) (hs : 4≤s) (xp : 0<X) (sp : 0<S)
    (tp : 0<T) (wp : 0<w) (side : s≤K) (high : 4*K<p^j)
    (xd : X ∣ p^j) (full : p^j ∣ V)
    (sa : s*S=K) (wt : w*T=K) (ve : v=X*w)
    (alt : s^2+v^2=V^2+1 ∨ s^2+V^2=v^2+1) :
    X^6 ≤ 512*K*T^6 := by
  have bs := sa.trans wt.symm
  obtain ⟨order,small⟩ := oriented_order hp hs xp sp tp side high xd full bs ve alt
  have small' : X^2*S^2 ≤ K*T := by
    apply Nat.le_of_mul_le_mul_left _ wp
    nlinarith only [Nat.mul_le_mul_right (S^2) small.le,congrArg (·^2) sa,congrArg (· * K) wt]
  have b : X^4 ≤ 14*K*T^2 := by
    have h : 8*(s+1)≤10*K := by omega
    have ht : T ≤ T^2 := Nat.le_self_pow (by decide) T
    nlinarith only [order,small',Nat.mul_le_mul_right (T^2) h,Nat.mul_le_mul_left K ht]
  by_cases hi : X≤4*T^2
  · nlinarith only [Nat.mul_le_mul b (Nat.pow_le_pow_left hi 2),Nat.zero_le (K*T^6)]
  have big : 4*T^2<X := by omega
  have low : X^3≤p^j := by
    apply Nat.le_of_mul_le_mul_left _ xp
    nlinarith only [b,Nat.mul_le_mul_right K big.le,Nat.mul_le_mul_right X high.le,
      Nat.zero_le (K*T^2)]
  have x3 : X^3 ∣ p^j := by
    obtain ⟨i,_,eq⟩ := (Nat.dvd_prime_pow hp).mp xd
    rw [eq,←pow_mul] at low ⊢
    exact Nat.pow_dvd_pow _ ((Nat.pow_le_pow_iff_right hp.one_lt).mp low)
  have mass := dvd_trans x3 full
  have vt : v*T=X*s*S := by rw [ve,mul_assoc,←bs];ring
  obtain ⟨d,H,dp,_,size,dr⟩ := make_drift hs tp big ve bs (dvd_trans xd full) alt
  obtain ⟨step,close,eq⟩ := drift_aux dr dp big wp sp sa wt size
  by_cases same : H=T
  · rw [same] at dr
    obtain ⟨e,z⟩ := diagonal dr tp xp dp vt
    have m := diagonal_bound tp xp dp step mass e z
    exact le_trans (m.trans (by omega : 108*K≤512*K)) (Nat.le_mul_of_pos_right _ (pow_pos tp 6))
  have off := off_diagonal big dp same step close eq
  have delta := (gap_part hs (show X ∣ v from ⟨w,ve⟩) (dvd_trans xd full) alt).1
  have div : X^2 ∣ 2*(s-1) ∨ X^2 ∣ 2*(s+1) := by
    obtain ⟨i,_,e⟩ := (Nat.dvd_prime_pow hp).mp xd
    rw [e,←pow_mul] at delta ⊢
    exact near_sign hp (by omega : 1<s) delta
  have sv : v^2*T^2=X^2*S^2*s^2 := by rw [←mul_pow,vt];ring
  have third := third_order hs tp sp big sv alt delta mass div
  have h1 : 64*(s+1)≤80*K := by omega
  have h2 := Nat.pow_le_pow_right tp (show 4≤6 by decide)
  have h3 := Nat.pow_le_pow_right tp (show 5≤6 by decide)
  nlinarith only [third,off,Nat.mul_le_mul_right (T^4) h1,Nat.mul_le_mul_left K h2,
    Nat.mul_le_mul_left K h3,Nat.zero_le (K*T^6)]

theorem oriented_advanced (hp : p.Prime) (hj : 0<j) (hs : 4≤s) (hk : 0<K)
    (high : 4*K<p^j) (sv : s≤v)
    (sd : s ∣ p^j*K) (vd : v ∣ p^j*K) (full : p^j ∣ V)
    (alt : s^2+v^2=V^2+1 ∨ s^2+V^2=v^2+1) :
    (p^j)^6 ≤ 4096*K^7 := by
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
  have h := reduced_six hp hs xp sp tp wp side high xd full sa.symm wt.symm ve alt
  have b : (p^j)^2*T^2 ≤ 2*X^2*K^2 := by
    have z := Nat.mul_le_mul_right (T^2) bound
    rw [ve] at z
    nlinarith only [z,congrArg (· * (X^2)) (congrArg (·^2) wt)]
  apply Nat.le_of_mul_le_mul_left _ (pow_pos tp 6)
  nlinarith only [Nat.pow_le_pow_left b 3,Nat.mul_le_mul_right (K^6) h]

theorem power_seven_thirteenths (W : Wedge ((p^j*k)^2) r s t u)
    (hp : p.Prime) (hj : 0<j) : (p^j)^12 ≤ 4096*k^14 := by
  have side := W.small_side hp
  have base := W.level.trans side
  have kp : 0<k^2 := by omega
  by_cases low : (p^j)^2 ≤ 4*k^2
  · have h := Nat.pow_le_pow_left low 6
    nlinarith only [h,Nat.mul_le_mul_right (k^12) (show 1≤k^2 by omega)]
  have high : 4*k^2<p^(j*2) := by rw [pow_mul];omega
  have e : (p^j*k)^2=p^(j*2)*k^2 := by rw [pow_mul,mul_pow]
  have h2 : 0<j*2 := Nat.mul_pos hj (by decide)
  have sd := W.sd
  have td := W.td
  have ud := W.ud
  rw [e] at sd td ud
  suffices d : (p^(j*2))^6 ≤ 4096*(k^2)^7 by rw [pow_mul,←pow_mul (p^j),←pow_mul k] at d;exact d
  rcases W.maximum_power hp h2 (by rw [e];exact Nat.dvd_mul_right _ _) with a|a|a
  · have := Nat.le_of_dvd W.sp a
    omega
  · exact oriented_advanced hp h2 W.sides kp high (W.st.trans W.tu.le) sd ud a (Or.inr W.eq)
  exact oriented_advanced hp h2 W.sides kp high W.st sd td a (Or.inl W.eq)

#print axioms reduced_six
#print axioms oriented_advanced
#print axioms power_seven_thirteenths
end Wedge

variable {m p : ℕ}

theorem Exception.advanced (e : Exception p m) (b j : ℕ) (hp : b.Prime) (hj : 0<j)
    (d : b^j ∣ m) : (b^j)^26 ≤ 4096*m^14 := by
  obtain ⟨s,t,u,w⟩ := e.model
  obtain ⟨k,hk⟩ := d
  rw [hk] at w ⊢
  have a := Nat.mul_le_mul_left ((b^j)^14) (w.power_seven_thirteenths hp hj)
  rw [mul_pow]
  nlinarith only [a]

end PowerBound
namespace EulerBrick
variable {a b c : ℕ+} {p m : ℕ}

theorem IsPerfectCuboid.cofactor_seven_thirteenths (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (u : ℕ+) (hu : u = a ∨ u = b ∨ u = c)
    (hp : p.Prime) (ha : normalizedEdge u = p*m) (hm : m < p)
    (b j : ℕ) (hb : b.Prime) (hj : 0<j) (d : b^j ∣ m) :
    (b^j)^26 ≤ 4096*m^14 := by
  have e := (h.all_edge_prime_alternative hprim u hu hp ha).resolve_left (not_le.mpr hm)
  exact e.advanced b j hb hj d

end EulerBrick
#print axioms EulerBrick.IsPerfectCuboid.cofactor_seven_thirteenths
