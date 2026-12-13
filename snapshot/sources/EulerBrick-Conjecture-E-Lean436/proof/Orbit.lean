import BrickReduction

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PrimeBrick

variable {P Q F Y Z : ℤ} {n : ℕ}

def orbit (P : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,1)
  | n+1 =>
    let a := orbit P n
    ((2*P+1)*a.1 + 2*P*a.2, (2*P+1)*a.2 + 2*(P+1)*a.1)

abbrev u (P : ℤ) (n : ℕ) := (orbit P n).1
abbrev w (P : ℤ) (n : ℕ) := (orbit P n).2

theorem u_zero (P : ℤ) : u P 0 = 1 := rfl
theorem w_zero (P : ℤ) : w P 0 = 1 := rfl
theorem u_succ (P : ℤ) (n : ℕ) : u P (n+1) = (2*P+1)*u P n + 2*P*w P n := rfl
theorem w_succ (P : ℤ) (n : ℕ) : w P (n+1) = (2*P+1)*w P n + 2*(P+1)*u P n := rfl

theorem unit_shrink (hP : 4 ≤ P) (hy : 1 < Y) (hz : 0 < Z)
    (h : (P+1)*Y^2-P*Z^2=1) :
    0 < (2*P+1)*Y - 2*P*Z ∧ (2*P+1)*Y - 2*P*Z < Y ∧
    0 < (2*P+1)*Z - 2*(P+1)*Y := by
  have hp : 0 < P := by omega
  have hy0 : 0 < Y := by omega
  have hlt : Y < Z := by
    by_contra! hle
    have h1 := mul_nonneg (sub_nonneg.mpr hle) (by omega : 0 ≤ Y+Z)
    nlinarith only [h, hy, mul_nonneg hp.le h1]
  have hlarge : 2*P+1 ≤ Y := by
    have h1 := mul_nonneg (by omega : 0 ≤ Z-Y-1) (by omega : 0 ≤ Z+Y)
    have h2 := mul_nonneg hp.le h1
    by_contra! hle
    have h3 := mul_nonneg (by omega : 0 ≤ 2*P-Y) hy0.le
    nlinarith only [h, h2, h3, mul_pos hp (sub_pos.mpr hlt)]
  constructor
  · have hs : ((2*P+1)*Y)^2 - (2*P*Z)^2 = Y^2 + 4*P := by
      linear_combination 4*P*h
    by_contra! hle
    have h1 : 0 ≤ (2*P+1)*Y+2*P*Z := by positivity
    nlinarith only [hs, hp, sq_nonneg Y, mul_nonpos_of_nonpos_of_nonneg hle h1]
  constructor
  · nlinarith only [mul_lt_mul_of_pos_left hlt hp]
  · have hs : P*(((2*P+1)*Z)^2 - (2*(P+1)*Y)^2) = (P+1)*Y^2 - (2*P+1)^2 := by
      linear_combination -(2*P+1)^2*h
    by_contra! hle
    have h1 : 0 ≤ (2*P+1)*Z+2*(P+1)*Y := by positivity
    have h2 := mul_nonpos_of_nonneg_of_nonpos hp.le (mul_nonpos_of_nonpos_of_nonneg hle h1)
    have h3 := mul_nonneg (sub_nonneg.mpr hlarge) (by omega : 0 ≤ Y+(2*P+1))
    nlinarith only [hs, h2, h3, mul_pos hp (sq_pos_of_pos hy0)]

theorem classify {Y Z : ℤ} (hP : 4 ≤ P) (hy : 0 < Y) (hz : 0 < Z)
    (h : (P+1)*Y^2-P*Z^2=1) : ∃ n : ℕ, u P n = Y ∧ w P n = Z := by
  by_cases h1 : Y = 1
  · have he : Z^2 = 1^2 := by
      rw [h1] at h
      apply mul_left_cancel₀ (by omega : P ≠ 0)
      linear_combination -h
    exact ⟨0, h1.symm, by rw [w_zero]; rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h <;> omega⟩
  obtain ⟨hlo,hlt,hz'⟩ := unit_shrink hP (by omega) hz h
  have hnew : (P+1)*((2*P+1)*Y-2*P*Z)^2-P*((2*P+1)*Z-2*(P+1)*Y)^2=1 := by
    linear_combination h
  obtain ⟨n, hn, hn'⟩ := classify hP hlo hz' hnew
  exact ⟨n+1, by rw [u_succ, hn, hn']; ring, by rw [w_succ, hn, hn']; ring⟩
termination_by Y.toNat
decreasing_by exact (Int.toNat_lt_toNat hy).mpr hlt

theorem sequence_form {p e : ℕ} (hp : p.Prime) (he : P = (p : ℤ)^e)
    (hP : P = 4 ∨ P = 9 ∨ 16 ≤ P) (hQ : 1 < Q)
    (h : (P*Q-1)^2 + P*(Q-1)^2 = F^2) :
    ∃ n : ℕ, (P-1)*w P n = (P+1)*Q-2 := by
  have h4 : 4 ≤ P := by omega
  have hnorm : (P+1)*F^2 - P*((P+1)*Q-2)^2 = (P-1)^2 := by
    linear_combination -(P+1)*h
  obtain ⟨⟨a,ha⟩, ⟨b,hb⟩, _⟩ := solve_pell hp he hP hnorm
  have hz : 0 < 2*b+1 := by
    by_contra! hle
    have hh := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ P-1) hle
    nlinarith only [hh, hb, mul_pos (show 0 < P+1 by omega) (show 0 < Q-1 by omega), h4]
  let r := if 0 < 2*a+1 then 2*a+1 else -(2*a+1)
  have hr : 0 < r := by unfold r; split <;> omega
  have hrs : r^2 = (2*a+1)^2 := by unfold r; split <;> ring
  have hnew : (P+1)*r^2-P*(2*b+1)^2=1 := by
    rw [ha, hb] at hnorm
    rw [hrs]
    apply mul_left_cancel₀ (pow_ne_zero 2 (by omega : P-1 ≠ 0))
    linear_combination hnorm
  obtain ⟨n, _, hw⟩ := classify h4 hr hz hnew
  exact ⟨n, by rw [hw, hb]⟩

theorem phase (hP : 4 ≤ P) (h : (P-1)*w P n = (P+1)*Q-2) : Even n := by
  have hw (r : ℕ) : ∃ t : ℤ, w P r = (-1)^r + (P+1)*t := by
    induction r with
    | zero => exact ⟨0, by rw [w_zero]; ring⟩
    | succ r ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨2*(w P r + u P r)-t, ?_⟩
      rw [w_succ, pow_succ]
      linear_combination -ht
  rcases Nat.even_or_odd n with he|ho
  · exact he
  obtain ⟨t, ht⟩ := hw n
  rw [ho.neg_one_pow] at ht
  have hd : P+1 ∣ 4 := ⟨Q+1-(P-1)*t, by linear_combination h-(P-1)*ht⟩
  have := Int.le_of_dvd (by decide : (0:ℤ) < 4) hd
  omega

theorem growth (hP : 4 ≤ P) (n : ℕ) :
    0 < u P n ∧ (2*P)^n ≤ w P n := by
  have hp : 0 < P := by omega
  induction n with
  | zero => simp [u_zero, w_zero]
  | succ n ih =>
    obtain ⟨hu, hw⟩ := ih
    have hw0 : 0 < w P n := lt_of_lt_of_le (by positivity) hw
    rw [u_succ, w_succ, pow_succ]
    constructor
    · positivity
    · nlinarith only [hw0, mul_pos (show 0 < 2*(P+1) by omega) hu,
        mul_le_mul_of_nonneg_left hw (show 0 ≤ 2*P by omega)]

theorem index_lt {v : ℕ} (hP : 4 ≤ P) (hv : 0 < v)
    (h : (P-1)*w P n = (P+1)*P^v-2) : n < v := by
  by_contra! hle
  have hp : 0 < P := by omega
  have h2 : (2 : ℤ) ≤ 2^n := by
    have hx := pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) (by omega : 1 ≤ n)
    rwa [pow_one] at hx
  have hx : P^v ≤ P^n := pow_le_pow_right₀ (by omega) hle
  have hY := (growth hP n).2
  rw [mul_pow] at hY
  have hw : 2*P^v ≤ w P n := le_trans (mul_le_mul h2 hx (by positivity) (by positivity)) hY
  nlinarith only [h, mul_le_mul_of_nonneg_left hw (show 0 ≤ P-1 by omega),
    mul_pos (show 0 < P-3 by omega) (show 0 < P^v by positivity)]

#print axioms sequence_form
#print axioms phase
#print axioms index_lt

end PrimeBrick
