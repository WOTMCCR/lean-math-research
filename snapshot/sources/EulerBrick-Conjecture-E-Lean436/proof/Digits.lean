import Orbit

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace PrimeBrick

variable {P Q F Y Z : ℤ} {n v : ℕ}

theorem expansion (P : ℤ) (n : ℕ) :
    ∃ a b c : ℤ, u P n = 1 + 2*n*(n+1)*P + P^2*a ∧
      w P n = 2*n+1+P*b ∧
      3*b = 2*n*(n+1)*(2*n+1) + P*c := by
  induction n with
  | zero => exact ⟨0, 0, 0, by simp [u_zero], by simp [w_zero], by simp⟩
  | succ n ih =>
    obtain ⟨a,b,c,ha,hb,hc⟩ := ih
    refine ⟨(2*P+1)*a+4*n*(n+1)+2*b,
      (2*P+1)*b+4*(n+1)+4*(P+1)*n*(n+1)+2*(P+1)*P*a,
      (2*P+1)*c+8*n*(n+1)*(n+2)+6*(P+1)*a, ?_, ?_, ?_⟩
    · rw [u_succ, ha, hb, Nat.cast_succ]
      ring
    · rw [w_succ, ha, hb, Nat.cast_succ]
      ring
    · rw [Nat.cast_succ]
      linear_combination (2*P+1)*hc

theorem residue2 (h : (P-1)*w P n = (P+1)*Q-2) (hd : P^2 ∣ Q) :
    ∃ a b : ℤ, 2*n-1 = P*a ∧ 6*(a-1) = P*b := by
  obtain ⟨_, b, c, _, h2, h3⟩ := expansion P n
  obtain ⟨d, hd⟩ := hd
  rw [hd] at h
  let r := w P n - (P+1)^2*d
  have h4 : w P n = 2+2*P+P^2*r := by
    unfold r
    linear_combination -(P+1)*h
  let a := 2+P*r-b
  have ha : 2*n-1 = P*a := by
    unfold a
    linear_combination h4-h2
  let q : ℤ := 2*n-1
  refine ⟨a, 6*r-a*(q^2+6*q+11)-2*c, ha, ?_⟩
  have he : 6*(a-1) = 6+6*P*r-6*b := by unfold a; ring
  rw [he]
  unfold q
  linear_combination -2*h3 - ((2*(n:ℤ)-1)^2+6*(2*(n:ℤ)-1)+11)*ha

theorem digit_bound (hP : 4 ≤ P) (hmod : 4 ∣ P-1)
    (h : (P-1)*w P n = (P+1)*Q-2) (hd : P^2 ∣ Q) :
    2*P^2 + 3*P + 3 ≤ 6*(n : ℤ) := by
  obtain ⟨a,b,ha,hb⟩ := residue2 h hd
  obtain ⟨t, ht⟩ := phase hP h
  obtain ⟨l, hl⟩ := hmod
  have ht' : (n : ℤ) = t+t := by exact_mod_cast ht
  have ha0 : 0 < a := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with hz|hneg
    · rw [hz] at ha; omega
    · have h1 := mul_le_mul_of_nonneg_left (show a ≤ -1 by omega) (by omega : 0 ≤ P)
      linarith only [ha, h1, hP, Nat.cast_nonneg (α := ℤ) n]
  have ha4 : a = 4*((t:ℤ)-l*a-1) + 3 := by
    linear_combination -ha+2*ht'-a*hl
  have ha3 : 3 ≤ a := by omega
  have hb0 : 0 < b := by
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ P by omega) hle
    omega
  have hb4 : (4 : ℤ) ∣ b := by
    refine ⟨6*((t:ℤ)-l*a-1)+3-l*b, ?_⟩
    linear_combination -hb+6*ha4-b*hl
  have hb' := Int.le_of_dvd hb0 hb4
  have hb'' := mul_le_mul_of_nonneg_left hb' (show 0 ≤ P by omega)
  have hs : 4*P ≤ 6*(a-1) := by linarith only [hb, hb'']
  have ht'' := mul_le_mul_of_nonneg_left hs (show 0 ≤ P by omega)
  linarith only [ha, ht'']

theorem size_bound (hP : 4 ≤ P) (hmod : 4 ∣ P-1) (hv : 2 ≤ v)
    (h : (P-1)*w P n = (P+1)*P^v-2) : 2*P^2 + 3*P + 3 < 6*(v : ℤ) := by
  have h1 := digit_bound hP hmod h (pow_dvd_pow P hv)
  have h2 := index_lt hP (by omega) h
  omega

end PrimeBrick

namespace PerfectCuboid.BrickPrimePower

open PrimeBrick

theorem BrickEq.rigid {p m s : ℕ} (hp : p.Prime) (hm : 0 < m) (hs : 0 < s)
    (h : BrickEq p m s) :
    ∃ v, s = m*v ∧ 4 ∣ v ∧ 2*(p^(2*m))^2 + 3*p^(2*m) + 3 < 6*v := by
  have hr : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by
    rintro rfl
    exact BrickEq.not_two hm hs h)
  have hm4 : (4 : ℤ) ∣ (p : ℤ)^(2*m)-1 := by
    have hodd : Odd p := ⟨p/2, by omega⟩
    obtain ⟨t, ht⟩ := (hodd.pow : Odd (p^m))
    have ht' : (p : ℤ)^m = 2*t+1 := by exact_mod_cast ht
    rw [Nat.mul_comm, pow_mul, ht']
    exact ⟨(t : ℤ)^2+t, by ring⟩
  have hbase := power_size hp hm
  obtain ⟨r, e⟩ := h.four_dvd hp hm hs
  let v := 4*r
  have hev : s = m*v := by unfold v; rw [e]; ring
  have hr0 : 0 < r := by
    by_contra! hr'
    rw [show r = 0 by omega, mul_zero] at e
    omega
  have hv : 2 ≤ v := by unfold v; omega
  refine ⟨v, hev, ⟨r, rfl⟩, ?_⟩
  obtain ⟨F, hf⟩ := h
  have hq : 1 < (p : ℤ)^(2*s) := by have := power_size hp hs; omega
  obtain ⟨n, hn⟩ := sequence_form hp rfl hbase hq hf
  rw [hev, ← Nat.mul_assoc, pow_mul _ (2*m) v] at hn
  have hs' := size_bound (by omega : 4 ≤ (p : ℤ)^(2*m)) hm4 hv hn
  exact_mod_cast hs'

#print axioms PrimeBrick.expansion
#print axioms PrimeBrick.digit_bound
#print axioms BrickEq.rigid

end PerfectCuboid.BrickPrimePower
