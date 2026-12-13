import BrickReduction
import Foundation

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace PrimeBrick

open PerfectCuboid.BrickPrimePower

variable {p i j k b c d e f : ℕ}

theorem leg (hp : p.Prime) (hb : 0 < b) (h : (p^k)^2 + b^2 = d^2) :
    ∃ i < k, 2*b = p^i*(p^(2*(k-i))-1) := by
  have hpk := pow_pos hp.pos k
  have hbd : b < d := by nlinarith
  have hd : (d-b)*(d+b) = p^(2*k) := by
    rw [Nat.mul_comm 2, pow_mul]
    have hsub : d-b+b = d := Nat.sub_add_cancel hbd.le
    nlinarith only [h, congrArg (· * (d+b)) hsub]
  obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow hp).mp
    (show d-b ∣ p^(2*k) from ⟨d+b, hd.symm⟩)
  have hg : d+b = p^(2*k-i) := by
    apply Nat.mul_left_cancel (pow_pos hp.pos i)
    rw [← pow_add, Nat.add_sub_of_le hi, ← he, hd]
  have hik : i < k := by
    by_contra! hle
    have := Nat.pow_le_pow_right hp.pos (by omega : 2*k-i ≤ i)
    omega
  have hsum : d+b = p^i * p^(2*(k-i)) := by
    rw [hg, ← pow_add, show i+2*(k-i)=2*k-i by omega]
  refine ⟨i, hik, ?_⟩
  rw [Nat.mul_sub, Nat.mul_one, ← hsum]
  omega

theorem no_double {x y : ℕ} (hx : 0 < x) (h : 2*x^2 = y^2) : False := by
  have hd : 2 ∣ y := Nat.prime_two.dvd_of_dvd_pow (n := 2) ⟨x^2, h.symm⟩
  obtain ⟨t, rfl⟩ := hd
  have hh : 2*t^2 = x^2 := by nlinarith only [h]
  have ht : 0 < t := by nlinarith
  have hlt : t < x := by nlinarith
  exact no_double ht hh
termination_by x
decreasing_by exact hlt

theorem lift_square (hp : p.Prime) {n : ℕ} (hd : (p^i)^2 ∣ n^2) : p^i ∣ n := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    have hdiv : p ∣ n := hp.dvd_of_dvd_pow (n := 2)
      (dvd_trans (dvd_pow (dvd_pow (dvd_refl p) (Nat.succ_ne_zero i)) (by decide)) hd)
    obtain ⟨t, rfl⟩ := hdiv
    obtain ⟨s, hs⟩ := hd
    rw [mul_pow, pow_succ' p i, mul_pow, Nat.mul_assoc] at hs
    have h' : (p^i)^2 ∣ t^2 := ⟨s, Nat.mul_left_cancel (pow_pos hp.pos _) hs⟩
    rw [pow_succ']
    exact Nat.mul_dvd_mul_left p (ih h')

theorem equation (hp : p.Prime) (hij : i < j) (hjk : j < k)
    (hb : 2*b = p^i*(p^(2*(k-i))-1))
    (hc : 2*c = p^j*(p^(2*(k-j))-1)) (hf : b^2+c^2=f^2) :
    BrickEq p (j-i) (k-j) := by
  let m := j-i
  let s := k-j
  let A := p^(2*m)*p^(2*s)-1
  let B := p^(2*s)-1
  have hb' : 2*b = p^i*A := by
    unfold A m s
    rw [← pow_add, show 2*(j-i)+2*(k-j)=2*(k-i) by omega]
    exact hb
  have hc' : 2*c = p^i*p^m*B := by
    unfold m B s
    rw [← pow_add, Nat.add_sub_of_le hij.le]
    exact hc
  have hs : (2*f)^2 = (p^i)^2*(A^2+p^(2*m)*B^2) := by
    calc
      _ = (2*b)^2+(2*c)^2 := by rw [mul_pow, mul_pow, mul_pow, ← hf]; ring
      _ = _ := by rw [hb', hc', Nat.mul_comm 2 m, pow_mul]; ring
  obtain ⟨z, hz⟩ := lift_square hp (show (p^i)^2 ∣ (2*f)^2 from ⟨_, hs⟩)
  rw [hz, mul_pow] at hs
  have he := Nat.mul_left_cancel (pow_pos (pow_pos hp.pos i) 2) hs
  have hA : 1 ≤ p^(2*m)*p^(2*s) := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hp.pos _)
  have hB : 1 ≤ p^(2*s) := pow_pos hp.pos _
  have hZ := congrArg (fun v : ℕ => (v : ℤ)) he.symm
  unfold A B at hZ
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_sub hA, Nat.cast_sub hB,
    Nat.cast_one] at hZ
  exact ⟨z, hZ⟩

theorem edge_equation (hp : p.Prime) (hb : 0 < b) (hc : 0 < c)
    (hd : (p^k)^2 + b^2 = d^2) (he : (p^k)^2+c^2=e^2) (hf : b^2+c^2=f^2) :
    ∃ i m s, i+m+s=k ∧ 0<m ∧ 0<s ∧ BrickEq p m s := by
  obtain ⟨i, hi, hu⟩ := leg hp hb hd
  obtain ⟨j, hj, hv⟩ := leg hp hc he
  rcases lt_trichotomy i j with h|h|h
  · exact ⟨i, j-i, k-j, by omega, by omega, by omega, equation hp h hj hu hv hf⟩
  · subst j
    have hbc : b=c := by omega
    subst c
    exact False.elim (no_double hb (y := f) (by omega))
  · exact ⟨j, i-j, k-i, by omega, by omega, by omega,
      equation hp h hi hv hu (f := f) (by rw [Nat.add_comm, hf])⟩

end PrimeBrick

namespace EulerBrick

variable {a b c : ℕ+} {p k : ℕ}

theorem IsEulerBrick.power_edge_condition (h : IsEulerBrick a b c)
    (hp : p.Prime) (he : (a : ℕ) = p^k) :
    p ≠ 2 ∧ ∃ i m s, i+m+s=k ∧ 0<m ∧ 0<s ∧ 4*m ∣ s ∧
      PerfectCuboid.BrickPrimePower.BrickEq p m s := by
  simp only [IsEulerBrick, squareNat, PNat.add_coe, PNat.pow_coe, he] at h
  obtain ⟨⟨d, hd⟩, ⟨e, hf⟩, ⟨f, hg⟩⟩ := h
  obtain ⟨i, m, s, hs, hm, ht, hq⟩ := PrimeBrick.edge_equation hp b.2 c.2 hd hf hg
  refine ⟨?_, i, m, s, hs, hm, ht, hq.four_dvd hp hm ht, hq⟩
  rintro rfl
  exact PerfectCuboid.BrickPrimePower.BrickEq.not_two hm ht hq

theorem IsEulerBrick.no_power_of_two (h : IsEulerBrick a b c)
    (u : ℕ+) (hu : u=a ∨ u=b ∨ u=c) (k : ℕ) : (u : ℕ) ≠ 2^k := by
  intro he
  rcases hu with rfl|rfl|rfl
  · exact (h.power_edge_condition Nat.prime_two he).1 rfl
  · have h' : IsEulerBrick u a c := by
      simpa only [IsEulerBrick, add_comm, and_assoc, and_left_comm, and_comm] using h
    exact (h'.power_edge_condition Nat.prime_two he).1 rfl
  · have h' : IsEulerBrick u b a := by
      simpa only [IsEulerBrick, add_comm, and_assoc, and_left_comm, and_comm] using h
    exact (h'.power_edge_condition Nat.prime_two he).1 rfl

#print axioms IsEulerBrick.power_edge_condition
#print axioms IsEulerBrick.no_power_of_two

end EulerBrick
