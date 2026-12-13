import SecondOrder

/-! Orient the two largest denominators by which one contains the full power. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 6000000
namespace PowerBound
namespace Wedge
variable {p j k n r m s t u v V S T X w K B : ℕ}

theorem gap_part (hs : 4≤s) (xd : X ∣ v) (xh : X ∣ V)
    (h : s^2+v^2=V^2+1 ∨ s^2+V^2=v^2+1) :
    X^2 ∣ s^2-1 ∧ X*v<s^2 := by
  have hi : 1<s^2 := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_left hs 2)
  have dv := pow_dvd_pow_of_dvd xd 2
  have dV := pow_dvd_pow_of_dvd xh 2
  rcases h with f|f
  · have lt : v<V := by
      by_contra! low
      have := Nat.pow_le_pow_left low 2
      omega
    have e : X ≤ V-v := Nat.le_of_dvd (by omega) (Nat.dvd_sub xh xd)
    refine ⟨show X^2 ∣ s^2-1 by rw [show s^2-1=V^2-v^2 by omega];exact Nat.dvd_sub dV dv,?_⟩
    have h := Nat.mul_le_mul_right v (show v+X≤V by omega)
    nlinarith only [h,f,Nat.mul_le_mul_right V lt.le]
  have lt : V<v := by
    by_contra! low
    have := Nat.pow_le_pow_left low 2
    omega
  have e : X ≤ v-V := Nat.le_of_dvd (by omega) (Nat.dvd_sub xd xh)
  refine ⟨show X^2 ∣ s^2-1 by rw [show s^2-1=v^2-V^2 by omega];exact Nat.dvd_sub dv dV,?_⟩
  have h := Nat.mul_le_mul_right v (show V+X≤v by omega)
  nlinarith only [h,f,Nat.mul_le_mul_right V lt.le]

theorem oriented_base (hp : p.Prime) (hj : 0<j) (hs : 4≤s) (hk : 0<K)
    (high : 4*K<p^j) (sv : s≤v)
    (sd : s ∣ p^j*K) (vd : v ∣ p^j*K) (full : p^j ∣ V)
    (alt : s^2+v^2=V^2+1 ∨ s^2+V^2=v^2+1) :
    s ∣ K ∧ (p^j)^2 ≤ 2*v^2 := by
  have vp : 0<v := by omega
  have Vp : 0<V := by
    by_contra! b
    have p1 := Nat.pow_le_pow_left hs 2
    rw [show V=0 by omega] at alt
    norm_num at alt
    rcases alt with f|f
    · omega
    have := Nat.pow_le_pow_left sv 2
    omega
  have k : p^j ≤ V := Nat.le_of_dvd Vp full
  have cmp : V^2 ≤ 2*v^2 := by
    have := Nat.pow_le_pow_left sv 2
    have := Nat.pow_le_pow_left hs 2
    rcases alt with h|h <;> omega
  have pv : p ∣ v := by
    by_contra f
    have h : v ∣ K := (hp.coprime_pow_of_not_dvd f).dvd_of_dvd_mul_left vd
    have vs := Nat.le_of_dvd hk h
    have vx := Nat.pow_le_pow_left vs 2
    have vi := Nat.pow_le_pow_left (show 4*K≤V by omega) 2
    nlinarith only [vx,vi,cmp,pow_pos hk 2]
  have pV := dvd_trans (dvd_pow (dvd_refl p) hj.ne') full
  have ps : ¬ p ∣ s := by
    intro e
    have da := dvd_pow pv (show 2 ≠ 0 by decide)
    have db := dvd_pow pV (show 2 ≠ 0 by decide)
    have ds := dvd_pow e (show 2 ≠ 0 by decide)
    apply hp.not_dvd_one
    rcases alt with f|f
    · apply (Nat.dvd_add_iff_right db).mpr
      rw [←f]
      exact Nat.dvd_add ds da
    apply (Nat.dvd_add_iff_right da).mpr
    rw [←f]
    exact Nat.dvd_add ds db
  exact ⟨(hp.coprime_pow_of_not_dvd ps).dvd_of_dvd_mul_left sd,
    (Nat.pow_le_pow_left k 2).trans cmp⟩

theorem oriented_order (hp : p.Prime) (hs : 4≤s) (xp : 0<X)
    (sp : 0<S) (tp : 0<T) (side : s≤K)
    (high : 4*K<p^j) (xd : X ∣ p^j) (full : p^j ∣ V)
    (base : s*S=w*T) (ve : v=X*w)
    (alt : s^2+v^2=V^2+1 ∨ s^2+V^2=v^2+1) :
    X^4 ≤ 4*X^2*S^2 + 8*(s+1)*T^2 ∧ X^2*w<s^2 := by
  obtain ⟨delta,lt⟩ := gap_part hs (show X ∣ v from ⟨w,ve⟩) (dvd_trans xd full) alt
  have div : X^2 ∣ 2*(s-1) ∨ X^2 ∣ 2*(s+1) := by
    obtain ⟨i,_,eq⟩ := (Nat.dvd_prime_pow hp).mp xd
    rw [eq,←pow_mul] at delta ⊢
    exact near_sign hp (by omega : 1<s) delta
  have low : X^2≤p^j := by
    rcases div with h|h
    · have := Nat.le_of_dvd (by omega : 0<2*(s-1)) h
      omega
    have := Nat.le_of_dvd (by omega : 0<2*(s+1)) h
    omega
  have mass := dvd_trans (twice_power hp xd low) full
  refine ⟨second_order hs tp xp sp base ve alt delta mass div,?_⟩
  rw [ve] at lt
  nlinarith only [lt]

#print axioms gap_part
#print axioms oriented_base
#print axioms oriented_order
end Wedge
end PowerBound
