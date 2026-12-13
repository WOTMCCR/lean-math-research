import Balanced
import Close

/-! Arithmetic conditions on the cofactor of an exceptional prime. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

namespace PowerBound
namespace Wedge
variable {p n r s t u x k q j m d : ℕ}

theorem small_side (w : Wedge ((q^j*k)^2) r s t u)
    (hp : q.Prime) : s ≤ k^2 := by
  have kp : 0<k := by
    have np := w.np
    by_contra! b
    rw [show k=0 by omega,mul_zero] at np
    exact (by decide : ¬(0:ℕ)<0^2) np
  have aux {v} (h : v ∣ (q^j*k)^2) (lo : s≤v) (p : ¬q ∣ v) : s ≤ k^2 := by
    rw [mul_pow,←pow_mul] at h
    have d : v ∣ k^2 := (hp.coprime_pow_of_not_dvd p).dvd_of_dvd_mul_left h
    exact lo.trans (Nat.le_of_dvd (pow_pos kp _) d)
  by_cases qs : q ∣ s
  · by_cases qt : q ∣ t
    · apply aux w.ud (w.st.trans w.tu.le)
      intro qu
      have h := Nat.dvd_add (dvd_pow qs (show 2≠0 by decide)) (dvd_pow qt (show 2≠0 by decide))
      rw [w.eq] at h
      exact hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_pow qu (show 2≠0 by decide))).mpr h)
    exact aux w.td w.st qt
  exact aux w.sd le_rfl qs

theorem power_max (w : Wedge ((q^j*k)^2) r s t u)
    (hp : q.Prime) (hj : 0<j) : (q^j)^2≤u := by
  have d : q^(j*2) ∣ (q^j*k)^2 := by rw [mul_pow,pow_mul];exact Nat.dvd_mul_right _ _
  rw [←pow_mul]
  rcases w.maximum_power hp (Nat.mul_pos hj (by decide)) d with a|b|c
  · exact (Nat.le_of_dvd w.sp a).trans (w.st.trans w.tu.le)
  · exact (Nat.le_of_dvd (w.sp.trans_le w.st) b).trans w.tu.le
  exact Nat.le_of_dvd (w.sp.trans_le (w.st.trans w.tu.le)) c

theorem second_power (w : Wedge ((q^j*k)^2) r s t u)
    (hp : q.Prime) (hj : 0<j) : 23≤k ∧ (q^j)^14 < 2^17*k^20 := by
  have a := w.small_side hp
  have b := w.power_max hp hj
  have big := w.level.trans a
  refine ⟨?_,?_⟩
  · by_contra! low
    have hh := Nat.pow_le_pow_left (show k≤22 by omega) 2
    norm_num at hh
    omega
  obtain ⟨c,g⟩ := Nat.exists_eq_add_of_le w.tu.le
  have e := w.eq
  have cut : c*(q^j)^2 < s^2 := by
    have h : c*u<s^2 := by
      rw [g] at e ⊢
      nlinarith only [e,Nat.zero_le (t*c)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ b) h
  have l := Nat.pow_lt_pow_left cut (show 7≠0 by decide)
  have sub := w.sublinear g.symm
  have res : (q^j)^14 < 2^17*s^10 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=s^4)
    rw [mul_pow] at l
    nlinarith only [l,Nat.mul_le_mul_right ((q^j)^14) sub]
  apply res.trans_le
  apply Nat.mul_le_mul_left
  exact (Nat.pow_le_pow_left a 10).trans (by rw [←pow_mul])

#print axioms small_side
#print axioms power_max
#print axioms second_power
end Wedge

variable {p m : ℕ}

theorem Exception.balanced (e : Exception p m) (q : ℕ) (hp : q.Prime) (d : q ∣ m) :
    q^2 ≤ m := by
  obtain ⟨s,t,u,w⟩ := e.model
  obtain ⟨k,hk⟩ := d
  rw [hk] at w ⊢
  exact (by rw [pow_two];exact Nat.mul_le_mul_left _ (w.balanced hp))

theorem Exception.powers (e : Exception p m) (q j : ℕ) (hp : q.Prime) (hj : 0<j)
    (d : q^j ∣ m) : 23*q^j ≤ m ∧ (q^j)^34 < 2^17*m^20 := by
  obtain ⟨s,t,u,w⟩ := e.model
  obtain ⟨k,hk⟩ := d
  rw [hk] at w ⊢
  obtain ⟨lo,hi⟩ := w.second_power hp hj
  constructor
  · rw [mul_comm]; exact Nat.mul_le_mul_left _ lo
  rw [mul_pow]
  have a := Nat.mul_lt_mul_of_pos_left hi (pow_pos (pow_pos hp.pos j) 20)
  nlinarith only [a]

end PowerBound

namespace EulerBrick
variable {a b c : ℕ+} {p m : ℕ}

theorem IsPerfectCuboid.cofactor_profile (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (u : ℕ+) (hu : u = a ∨ u = b ∨ u = c)
    (hp : p.Prime) (ha : normalizedEdge u = p*m) (hm : m < p) :
    (∀ q : ℕ, q.Prime → q ∣ m → q^2 ≤ m) ∧
    (∀ q j : ℕ, q.Prime → 0<j → q^j ∣ m → 23*q^j ≤ m ∧ (q^j)^34 < 2^17*m^20) := by
  have e := (h.all_edge_prime_alternative hprim u hu hp ha).resolve_left (not_le.mpr hm)
  exact ⟨e.balanced,e.powers⟩

end EulerBrick
#print axioms EulerBrick.IsPerfectCuboid.cofactor_profile
