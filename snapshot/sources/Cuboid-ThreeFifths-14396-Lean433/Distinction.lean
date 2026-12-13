import MainEdge

/-! The new whole-power bound is not a consequence of the preceding
length filters. This is a family of integers, not a family of cuboids. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4500000
namespace EulerBrick
namespace Comparison

def fifths (N : ℕ) : Prop := ∀ p k : ℕ, p.Prime → 0<k → p^k ∣ N → (p^k)^10 ≤ 32*N^6

theorem improved_family {j : ℕ} (hj : 4 ≤ j) :
    let N := (3:ℕ)^(5*j)*(3^(3*j)+2)
    prior N ∧ single N ∧ power N ∧ (∀ p : ℕ, p.Prime → p ∣ N → p^2 ≤ N) ∧ ¬fifths N := by
  let q := (3:ℕ)^(5*j)
  let m := (3:ℕ)^(3*j)+2
  let y := (3:ℕ)^j
  have eq : q = y^5 := by unfold q y;rw [mul_comm 5,pow_mul]
  have em : m = y^3+2 := by unfold m y;rw [mul_comm 3,pow_mul]
  have lo : 3^4 ≤ y := Nat.pow_le_pow_right (by decide) hj
  have yp : 0<y := by omega
  have pos : 0<m := by rw [em];omega
  have qpos : 0<q := pow_pos (by decide) _
  have le : m ≤ q := by
    rw [eq,em]
    nlinarith only [Nat.mul_le_mul_right (y^3) (show 3≤y^2 by
      have := Nat.le_self_pow (show 2≠0 by decide) y;omega),pow_pos yp 3]
  have cap : q ≤ m^2 := by
    rw [eq,em]
    exact (Nat.pow_le_pow_right yp (show 5≤3*2 by decide)).trans
      (by rw [pow_mul];exact Nat.pow_le_pow_left (by omega) _)
  have nm : ¬(3:ℕ) ∣ m := by
    have d : (3:ℕ) ∣ 3^(3*j) := dvd_pow (dvd_refl _) (by omega)
    unfold m
    omega
  have cop : q.Coprime m := (Nat.prime_three.coprime_pow_of_not_dvd nm).symm
  change prior (q*m) ∧ single (q*m) ∧ power (q*m) ∧
    (∀ p : ℕ, p.Prime → p ∣ q*m → p^2 ≤ q*m) ∧ ¬fifths (q*m)
  have top {p k : ℕ} (hp : p.Prime) (hd : p^k ∣ q*m) : p^k ≤ q :=
    (split hp cop hd).elim (Nat.le_of_dvd qpos) (fun e => (Nat.le_of_dvd pos e).trans le)
  have pm {p} (hp : Nat.Prime p) (hd : p ∣ q*m) : p ≤ m := by
    rcases hp.dvd_mul.mp hd with a|b
    · have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow a)
      rw [em]
      have := Nat.le_self_pow (show 3≠0 by decide) y
      omega
    exact Nat.le_of_dvd pos b
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p k hp _ hd
    apply (Nat.pow_le_pow_left (top hp hd) 3).trans
    rw [mul_pow]
    nlinarith only [Nat.mul_le_mul_left (q^2) cap]
  · intro p hp hd
    apply lt_of_le_of_lt (Nat.pow_le_pow_left (pm hp hd) 4)
    rw [mul_pow]
    nlinarith only [Nat.mul_le_mul_right (m^2) (Nat.pow_le_pow_left le 2),pow_pos pos 4]
  · intro p k hp _ hd
    have h : q^4≤m^7 := by
      rw [eq,em,←pow_mul]
      exact (Nat.pow_le_pow_right yp (show 5*4≤3*7 by decide)).trans
        (by rw [pow_mul];exact Nat.pow_le_pow_left (by omega) _)
    apply (Nat.pow_le_pow_left (top hp hd) 11).trans
    rw [mul_pow]
    nlinarith only [Nat.mul_le_mul_left (q^7) h,Nat.zero_le (q^7*m^7)]
  · intro p hp hd
    apply (Nat.pow_le_pow_left (pm hp hd) 2).trans
    rw [pow_two]
    exact Nat.mul_le_mul_right _ le
  intro h
  have b : q^10 ≤ 32*(q*m)^6 := h 3 (5*j) Nat.prime_three (by omega) (Nat.dvd_mul_right _ _)
  have bad : q^4 ≤ 32*m^6 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos qpos 6)
    rw [mul_pow] at b
    nlinarith only [b]
  have up := Nat.pow_le_pow_left (show m≤2*y^3 by rw [em];have := Nat.le_self_pow (show 3≠0 by decide) y;omega) 6
  rw [eq] at bad
  nlinarith only [bad,up,Nat.mul_le_mul_right (y^18) (Nat.pow_le_pow_left lo 2),pow_pos yp 18]

#print axioms improved_family
end Comparison
end EulerBrick
