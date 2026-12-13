import Fast
import BrickLeg

set_option autoImplicit false
set_option maxHeartbeats 3500000

namespace PrimeBrick.Cert

variable {P q n t e v : ℕ}

theorem congruent_index (hP : 4 ≤ (P : ℤ)) (h4 : (4 : ℤ) ∣ (P : ℤ)-1)
    (hv : 2 ≤ v) (h : (P-1 : ℤ)*w P n = (P+1 : ℤ)*(P : ℤ)^v-2) :
    ∃ k, n = base P + step P*k := by
  obtain ⟨a, _, ha, _⟩ := residue2 h (pow_dvd_pow (P:ℤ) hv)
  obtain ⟨j, hj⟩ := phase hP h
  obtain ⟨l, hl⟩ := h4
  have hj' : (n : ℤ) = j+j := by exact_mod_cast hj
  have ha0 : 0 < a := by
    by_contra! hle
    rcases eq_or_lt_of_le hle with hz|hneg
    · rw [hz] at ha; omega
    · have h1 := mul_le_mul_of_nonneg_left (show a ≤ -1 by omega) (by omega : 0 ≤ (P : ℤ))
      linarith only [ha, h1, hP, Nat.cast_nonneg (α := ℤ) n]
  let z := (j:ℤ)-l*a-1
  have ha4 : a = 4*z+3 := by
    unfold z
    linear_combination -ha + 2*hj'-a*hl
  have hz : 0 ≤ z := by omega
  have htw : 2*(n:ℤ) = 3*P+1+(2*(2*P:ℤ))*z.toNat := by
    rw [Int.toNat_of_nonneg hz]
    linear_combination ha+P*ha4
  have htw' : 2*n = 3*P+1+2*(2*P)*z.toNat := by exact_mod_cast htw
  exact ⟨z.toNat, by unfold base step; rw [Nat.mul_assoc 2 (2*P)] at htw'; omega⟩

theorem good.excludes (cert : good P t q e)
    (hP : 4 ≤ (P : ℤ)) (h4 : (4 : ℤ) ∣ (P : ℤ)-1) (hv : 2 ≤ v) (hv4 : 4 ∣ v)
    (h : (P-1 : ℤ)*w P n = (P+1 : ℤ)*(P : ℤ)^v-2) : False := by
  obtain ⟨ht,hq,hstep,he,hperiod,hpow,hbad⟩ := cert
  have : NeZero q := ⟨by omega⟩
  obtain ⟨k, hk⟩ := congruent_index hP h4 hv h
  let r := k % t
  have hr : r < t := Nat.mod_lt k ht
  let j := base P + step P*r
  have hj : j < 2^32 := by
    have h1 : base P < step P := by unfold base step; omega
    have h2 := Nat.mul_le_mul_left (step P) (show r+1 ≤ t by omega)
    rw [Nat.mul_succ] at h2
    unfold j
    omega
  have hej : n = j + (step P*t)*(k/t) := by
    calc
      _ = base P+step P*(r+t*(k/t)) := by unfold r; rw [Nat.mod_add_div, hk]
      _ = _ := by unfold j; ring
  have hw : W P q n = (cw P q j : ZMod q) := by
    rw [hej, repeat_period hstep hperiod, cw_ok P q hj]
  have hmod := congrArg (fun u : ℤ => (u : ZMod q)) h
  change (↑(((P:ℤ)-1)*w P n) : ZMod q) = ↑(((P:ℤ)+1)*(P:ℤ)^v-2) at hmod
  rw [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_one] at hmod
  unfold W at hw
  rw [hw] at hmod
  push_cast at hmod
  have heq : (((P-1)*cw P q j+2 : ℕ) : ZMod q) = (P+1 : ZMod q)*(P : ZMod q)^v := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ P)]
    push_cast
    linear_combination hmod
  have hpe : (P : ZMod q)^(4*e) = 1 := by
    rw [mpow_ok he] at hpow
    rw [← ZMod.natCast_zmod_val ((P : ZMod q)^(4*e)), hpow, Nat.cast_one]
  have hvp : ((P : ZMod q)^v)^e = 1 := by
    obtain ⟨z, rfl⟩ := hv4
    rw [← pow_mul, Nat.mul_right_comm 4 z e, pow_mul, hpe, one_pow]
  apply hbad ⟨r, hr⟩
  change mpow q ((P-1)*cw P q j+2) e = mpow q (P+1) e
  rw [mpow_ok (by omega : e < 2^32), mpow_ok (by omega : e < 2^32), heq,
      mul_pow, hvp, mul_one, Nat.cast_add, Nat.cast_one]

end PrimeBrick.Cert

namespace PerfectCuboid.BrickPrimePower

open PrimeBrick

theorem BrickEq.no_cert {p m s t q e : ℕ} (hp : p.Prime) (hm : 0 < m) (hs : 0 < s)
    (h : BrickEq p m s) (cert : Cert.good ((p^m)^2) t q e) : False := by
  have hr : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by
    rintro rfl
    exact BrickEq.not_two hm hs h)
  have hodd : Odd p := ⟨p/2, by omega⟩
  obtain ⟨t, ht⟩ := (hodd.pow : Odd (p^m))
  have hbase := power_size hp hm
  obtain ⟨r, he⟩ := h.four_dvd hp hm hs
  let v := 4*r
  have hev : s = m*v := by unfold v; rw [he]; ring
  have hr0 : 0 < r := by
    by_contra! hr'
    rw [show r = 0 by omega, mul_zero] at he
    omega
  have hv : 2 ≤ v := by unfold v; omega
  obtain ⟨F, hf⟩ := h
  have hq : 1 < (p : ℤ)^(2*s) := by have := power_size hp hs; omega
  obtain ⟨n, hn⟩ := sequence_form hp rfl hbase hq hf
  rw [hev, ← Nat.mul_assoc, pow_mul _ (2*m) v] at hn
  have hex : (((p^m)^2 : ℕ) : ℤ) = (p : ℤ)^(2*m) := by
    rw [Nat.mul_comm 2 m, pow_mul]
    push_cast
    rfl
  apply cert.excludes (n:=n) (by rw [hex]; omega) _ hv ⟨r,rfl⟩ (by rw [hex]; exact hn)
  rw [ht]
  push_cast
  exact ⟨(t : ℤ)^2+t, by ring⟩

#print axioms PrimeBrick.Cert.good.excludes
#print axioms BrickEq.no_cert

end PerfectCuboid.BrickPrimePower
