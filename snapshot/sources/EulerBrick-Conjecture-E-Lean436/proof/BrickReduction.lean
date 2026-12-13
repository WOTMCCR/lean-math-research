import PrimeDescent
import Mathlib.Algebra.Group.Even

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PrimeBrick

variable {P Q F Y Z : ℤ} {p e : ℕ}
theorem congruence (hp : p.Prime) (he : P = (p : ℤ)^e)
    (hP : P = 4 ∨ P = 9 ∨ 16 ≤ P)
    (h : (P*Q-1)^2 + P*(Q-1)^2 = F^2) : 4*(P-1) ∣ Q-1 := by
  have hnorm : (P+1)*F^2 - P*((P+1)*Q-2)^2 = (P-1)^2 := by
    linear_combination -(P+1)*h
  have hmark := (solve_pell hp he hP hnorm).2.2
  rcases hmark with ⟨a, ha⟩|⟨a, ha⟩
  · refine ⟨a, ?_⟩
    apply mul_left_cancel₀ (by omega : P+1 ≠ 0)
    linear_combination ha
  · have hh : P+1 ∣ 4 := ⟨Q+1-4*(P-1)*a, by linear_combination -ha⟩
    have := Int.le_of_dvd (by decide : (0:ℤ) < 4) hh
    omega

theorem quot_mod (hx : (4 : ℤ) ∣ P-1) (v : ℕ) : ∃ t : ℤ, P^v-1 = (P-1)*(4*t+v) := by
  obtain ⟨a, ha⟩ := hx
  induction v with
  | zero => exact ⟨0, by simp⟩
  | succ v ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨P*t+a*v, ?_⟩
    rw [pow_succ, Nat.cast_succ]
    linear_combination P*ht+(P-1)*v*ha

theorem exponent {b : ℤ} {m s : ℕ} (hb : 1 < b) (hm : 0 < m)
    (hd : b^m-1 ∣ b^s-1) : m ∣ s := by
  by_cases hz : s = 0
  · rw [hz]
    exact dvd_zero _
  have hpos : 0 < b^s-1 := sub_pos.mpr (one_lt_pow₀ hb hz)
  have hle : m ≤ s := by
    by_contra! hlt
    have h := pow_lt_pow_right₀ hb hlt
    have := Int.le_of_dvd hpos hd
    omega
  have he : b^s = b^m*b^(s-m) := by rw [← pow_add, Nat.add_sub_of_le hle]
  have hd' : b^m-1 ∣ b^(s-m)-1 := by
    obtain ⟨a, ha⟩ := hd
    exact ⟨a-b^(s-m), by linear_combination ha - he⟩
  have hi := exponent hb hm hd'
  rw [← Nat.add_sub_of_le hle]
  exact Nat.dvd_add (dvd_refl m) hi
termination_by s
decreasing_by omega

theorem power_size (hp : p.Prime) {m : ℕ} (hm : 0 < m) :
    (p : ℤ)^(2*m) = 4 ∨ (p : ℤ)^(2*m) = 9 ∨ 16 ≤ (p : ℤ)^(2*m) := by
  have hbase : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  rw [Nat.mul_comm, pow_mul]
  have h : 2 ≤ (p : ℤ)^m := by
    have := pow_le_pow_right₀ (by omega : 1 ≤ (p : ℤ)) (by omega : 1 ≤ m)
    rw [pow_one] at this
    omega
  rcases (show (p : ℤ)^m = 2 ∨ (p : ℤ)^m = 3 ∨ 4 ≤ (p : ℤ)^m by omega) with h|h|h
  · left; rw [h]; norm_num
  · right; left; rw [h]; norm_num
  · right; right; nlinarith only [h]

end PrimeBrick

namespace PerfectCuboid.BrickPrimePower

def BrickEq (p m s : ℕ) : Prop :=
  ∃ F : ℤ, ((p : ℤ) ^ (2 * m) * (p : ℤ) ^ (2 * s) - 1) ^ 2
    + (p : ℤ) ^ (2 * m) * ((p : ℤ) ^ (2 * s) - 1) ^ 2 = F ^ 2

open PrimeBrick

theorem BrickEq.residue {p m s : ℕ} (hp : p.Prime) (hm : 0 < m)
    (h : BrickEq p m s) :
    (4 : ℤ)*((p : ℤ)^(2*m)-1) ∣ (p : ℤ)^(2*s)-1 := by
  obtain ⟨F, h⟩ := h
  exact congruence hp rfl (power_size hp hm) h

theorem BrickEq.not_two {m s : ℕ} (hm : 0 < m) (hs : 0 < s) : ¬ BrickEq 2 m s := by
  intro h
  have h4 : (2 : ℤ) ∣ (2 : ℤ)^(2*s)-1 := by
    exact dvd_trans (dvd_mul_of_dvd_left (by decide : (2 : ℤ) ∣ 4) _)
      (by simpa using h.residue Nat.prime_two hm :
        (4 : ℤ)*((2 : ℤ)^(2*m)-1) ∣ (2 : ℤ)^(2*s)-1)
  have h2 : (2 : ℤ) ∣ (2 : ℤ)^(2*s) := dvd_pow (dvd_refl _) (by omega)
  omega

theorem BrickEq.dvd {p m s : ℕ} (hp : p.Prime) (hm : 0 < m)
    (h : BrickEq p m s) : m ∣ s := by
  have hd := dvd_trans (dvd_mul_left _ _) (h.residue hp hm)
  rw [pow_mul, pow_mul] at hd
  have hbase : 2 ≤ (p : ℤ) := by exact_mod_cast hp.two_le
  exact exponent (by nlinarith only [hbase] : 1 < (p : ℤ)^2) hm hd

theorem BrickEq.four_dvd {p m s : ℕ} (hp : p.Prime) (hm : 0 < m) (hs : 0 < s)
    (h : BrickEq p m s) : 4*m ∣ s := by
  have hr : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by
    rintro rfl
    exact BrickEq.not_two hm hs h)
  have ho : (4 : ℤ) ∣ (p : ℤ)^(2*m)-1 := by
    have hodd : Odd p := ⟨p/2, by omega⟩
    obtain ⟨t, ht⟩ := (hodd.pow : Odd (p^m))
    have ht' : (p : ℤ)^m = 2*t+1 := by exact_mod_cast ht
    rw [Nat.mul_comm, pow_mul, ht']
    exact ⟨(t : ℤ)^2+t, by ring⟩
  obtain ⟨v, rfl⟩ := h.dvd hp hm
  have hd := h.residue hp hm
  rw [← Nat.mul_assoc, pow_mul] at hd
  obtain ⟨a, ha⟩ := hd
  obtain ⟨t, ht⟩ := quot_mod ho v
  have hp0 := power_size hp hm
  have hv : (v : ℤ) = 4*(a-t) := by
    apply mul_left_cancel₀ (by omega : (p : ℤ)^(2*m)-1 ≠ 0)
    linear_combination ha - ht
  have hv' : 4 ∣ v := by exact_mod_cast (show (4 : ℤ) ∣ (v : ℤ) from ⟨a-t, hv⟩)
  rw [Nat.mul_comm 4 m]
  exact Nat.mul_dvd_mul_left m hv'

#print axioms BrickEq.residue
#print axioms BrickEq.not_two
#print axioms BrickEq.dvd
#print axioms BrickEq.four_dvd

end PerfectCuboid.BrickPrimePower
