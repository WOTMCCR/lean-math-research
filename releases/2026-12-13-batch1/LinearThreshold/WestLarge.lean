module
public import WestBernoulli
public import WestScale

@[expose] public section
namespace West

theorem growth_cube (k : ℕ) (hk : 52 ≤ k) :
    (k+3)^3 * 1323 ≤ k^3*2304 := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 125)
  calc
    _ = (5*(k+3))^3 * 1323 := by ring
    _ ≤ (6*k)^3*1323 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = k^3*285768 := by ring
    _ ≤ k^3*288000 := Nat.mul_le_mul_left _ (by decide)
    _ = _ := by ring

theorem overhead_large (k : ℕ) (hk : 52 ≤ k) :
    2*(49*k^3)*1323^((k+23)/3) ≤ 16*2304^((k+23)/3) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h : k < 55
    · rcases show k=52 ∨ k=53 ∨ k=54 by omega with rfl|rfl|rfl <;> decide +kernel
    let j := k-3
    have hj : 52 ≤ j := by unfold j;omega
    have hi := ih j (by unfold j;omega) hj
    rw [show k=j+3 by unfold j;omega,show (j+3+23)/3=(j+23)/3+1 by omega,pow_succ,pow_succ]
    calc
      _ = (2*49*1323^((j+23)/3))*((j+3)^3*1323) := by ring
      _ ≤ (2*49*1323^((j+23)/3))*(j^3*2304) := Nat.mul_le_mul_left _ (growth_cube j hj)
      _ = 2*(49*j^3)*1323^((j+23)/3)*2304 := by ring
      _ ≤ _ := le_trans (Nat.mul_le_mul_right _ hi) (le_of_eq (by ring))

theorem block_large (k : ℕ) (hk : 52 ≤ k) :
    16 * ((k+1)^k-k^k)^2 ≤ (49*k^3) * k^(k*2-3) := by
  have hu := upper_all k (by omega)
  have h : 4*((k+1)^k-k^k) ≤ 7*k^k := by omega
  calc
    _ = (4*((k+1)^k-k^k))^2 := by ring
    _ ≤ (7*k^k)^2 := Nat.pow_le_pow_left h 2
    _ = 49*k^(k*2) := by rw [mul_pow,← pow_mul,show (7:ℕ)^2 = 49 by decide]
    _ = _ := by rw [mul_assoc 49,← pow_add, Nat.add_sub_of_le (by omega : 3 ≤ k*2)]

theorem mode_large (k : ℕ) (hk : 52 ≤ k) :
    (8*18*k^3)*(3^3*(k*2-3)^(k*2-3)) ≤ 27*(k*2)^(k*2) := by
  have hh := lower_all (k*2-3) (by omega)
  calc
    _ = (27*(k*2)^3)*(18*(k*2-3)^(k*2-3)) := by ring
    _ ≤ (27*(k*2)^3)*(k*2-3+3)^(k*2-3) := Nat.mul_le_mul_left _ hh
    _ = _ := by
      rw [Nat.sub_add_cancel (by omega : 3 ≤ k*2),mul_assoc,← pow_add,Nat.add_sub_of_le (by omega : 3 ≤ k*2)]

theorem combine_large {k H W F Q : ℕ} (hk : 52 ≤ k)
    (hH : 16*H ≤ 49*k^3*F) (hW : 8*18*k^3*W ≤ 27*Q) :
    2*(H^((k+23)/3+1)*W^((k+23)/3)) ≤ F^((k+23)/3+1)*Q^((k+23)/3) := by
  have h : 2304*(H*W) ≤ 1323*(F*Q) := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by omega : 0 < k) (n := 3))
    calc
      _ = 16*H*(8*18*k^3*W) := by ring
      _ ≤ 49*k^3*F*(27*Q) := Nat.mul_le_mul hH hW
      _ = _ := by ring
  have h₁ := Nat.mul_le_mul hH (Nat.pow_le_pow_left h ((k+23)/3))
  have h₂ := overhead_large k hk
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (by decide : 0 < 16)
    (Nat.pow_pos (by decide : 0 < 2304) (n := (k+23)/3)))
  calc
    _ = 2*(16*H*(2304*(H*W))^((k+23)/3)) := by ring
    _ ≤ 2*(49*k^3*F*(1323*(F*Q))^((k+23)/3)) := Nat.mul_le_mul_left _ h₁
    _ = (2*(49*k^3)*1323^((k+23)/3))*(F^((k+23)/3+1)*Q^((k+23)/3)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ h₂

theorem large_certificate (k : ℕ) (hk : 52 ≤ k) : Certificate k 2 3 ((k+23)/3) k :=
  combine_large hk (block_large k hk) (mode_large k hk)

end West
