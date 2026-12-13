import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PrimeBrick

variable {P Q F Y Z : ℤ} {p e : ℕ}
theorem square_split (hp : p.Prime) {a b : ℕ} (hd : p^e ∣ a*b) :
    p^e ∣ a*a ∨ p^e ∣ b*b := by
  obtain ⟨u, v, hu, hv, huv⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp (show u ∣ p^e from ⟨v, huv.symm⟩)
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp
    (show v ∣ p^e from ⟨u, by rw [← huv, Nat.mul_comm]⟩)
  rw [← huv]
  rcases le_total i j with h|h
  · have h' : u ∣ v := by rw [hi, hj]; exact Nat.pow_dvd_pow _ h
    exact Or.inr (mul_dvd_mul (dvd_trans h' hv) hv)
  · have h' : v ∣ u := by rw [hi, hj]; exact Nat.pow_dvd_pow _ h
    exact Or.inl (mul_dvd_mul hu (dvd_trans h' hu))

theorem roots (hp : p.Prime) (he : P = (p : ℤ)^e) (hd : P ∣ (Y-1)*(Y+1)) :
    P ∣ 2*(Y-1) ∨ P ∣ 2*(Y+1) := by
  have hh : P ∣ (Y-1)*(Y-1) ∨ P ∣ (Y+1)*(Y+1) := by
    rw [he, ← Nat.cast_pow, Int.natCast_dvd, Int.natAbs_mul] at hd
    rw [he, ← Nat.cast_pow, Int.natCast_dvd, Int.natCast_dvd, Int.natAbs_mul, Int.natAbs_mul]
    exact square_split hp hd
  rcases hh with h|h
  · left
    rw [show 2*(Y-1) = (Y-1)*(Y+1)-(Y-1)*(Y-1) by ring]
    exact Int.dvd_sub hd h
  · right
    rw [show 2*(Y+1) = (Y+1)*(Y+1)-(Y-1)*(Y+1) by ring]
    exact Int.dvd_sub h hd

theorem small_factor {a : ℤ} (hp : 0 < P) (ha : 0 < a) (hb : a ≤ 2*P) (hd : P ∣ a) :
    a = P ∨ a = 2*P := by
  obtain ⟨s, hs⟩ := hd
  have h0 : 0 < s := by
    by_contra! hle
    have := mul_nonpos_of_nonneg_of_nonpos hp.le hle
    omega
  have h2 : s ≤ 2 := by
    by_contra! hlt
    have := mul_lt_mul_of_pos_left hlt hp
    nlinarith only [this, hs, hb]
  rcases (show s = 1 ∨ s = 2 by omega) with rfl|rfl <;> simp [hs, mul_comm]

theorem gap_sq {W L : ℤ} (hl : 0 ≤ L) (h1 : L^2 < W^2) (h2 : W^2 < (L+1)^2) : False := by
  rcases le_or_gt W L with h|h
  · rcases le_or_gt (-L) W with h'|h'
    · nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h'), h1]
    · have h' : L + 1 ≤ -W := by omega
      nlinarith only [mul_nonneg (sub_nonneg.mpr h') (by omega : 0 ≤ -W+(L+1)), h2]
  · have h' : L + 1 ≤ W := by omega
    nlinarith only [mul_nonneg (sub_nonneg.mpr h') (by omega : 0 ≤ W+(L+1)), h2]

theorem terminal (hp : p.Prime) (he : P = (p : ℤ)^e)
    (hP : P = 4 ∨ P = 9 ∨ 16 ≤ P) (hy : 0 < Y) (hsmall : Y ≤ P-1)
    (hn : (P+1)*Y^2 - P*Z^2 = (P-1)^2) : Y = P - 1 := by
  have h4 : 4 ≤ P := by omega
  have h2 : 1 < Y := by
    by_contra! h
    have hy1 : Y = 1 := by omega
    rw [hy1] at hn
    nlinarith only [hn, mul_pos (show 0 < P-3 by omega) (show 0 < P by omega),
      mul_nonneg (show 0 ≤ P by omega) (sq_nonneg Z)]
  have hd : P ∣ (Y-1)*(Y+1) :=
    ⟨P-2-Y^2+Z^2, by linear_combination hn⟩
  rcases roots hp he hd with h|h
  · rcases small_factor (by omega : 0 < P) (by omega) (by omega) h with hs|hs
    · by_cases hc : P = 4
      · omega
      have h16 : 16 ≤ P := by omega
      have hw : (2*Z)^2 = P^2 + P + 16 := by
        apply mul_left_cancel₀ (show P ≠ 0 by omega)
        linear_combination -4*hn + (P+1)*(2*Y+P+2)*hs
      exact False.elim (gap_sq (W := 2*Z) (L := P) (by omega)
        (by nlinarith only [h16, hw]) (by nlinarith only [h16, hw]))
    · omega
  · rcases small_factor (by omega : 0 < P) (by omega) (by omega) h with hs|hs
    · have h16 : 16 ≤ P := by omega
      have hw : (2*Z)^2 = P^2 - 7*P + 8 := by
        apply mul_left_cancel₀ (show P ≠ 0 by omega)
        linear_combination -4*hn + (P+1)*(2*Y+P-2)*hs
      exact False.elim (gap_sq (W := 2*Z) (L := P-4) (by omega)
        (by nlinarith only [h16, hw]) (by nlinarith only [h16, hw]))
    · omega

end PrimeBrick
