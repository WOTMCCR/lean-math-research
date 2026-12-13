module
public import WestMode
public import WestLegal
public import WestCompression

@[expose] public section
namespace West

theorem exact_slack :
    2 * (((41^33-40^33)^170)^16 * (41^246*894^5364)^15) ≤
       (40^5364)^16 * (935^5610)^15 := compressed_slack

theorem exponential_test {r d B C H F W Q N M L S : ℕ}
    (hB : B * F^N ≤ H^N) (hC : Q^N ≤ M * C * W^N)
    (hslack : S * (H^r * W^d) ≤ F^r * Q^d)
    (hov : L^r * M^d < S^N) (hf : 0 < F) (hq : 0 < Q) (hc : 0 < C) :
    (L*B)^r < C^d := by
  have h₁ := Nat.mul_le_mul (Nat.pow_le_pow_left hB r) (Nat.pow_le_pow_left hC d)
  have h₂ := Nat.pow_le_pow_left hslack N
  have h₃ := Nat.mul_lt_mul_of_pos_right hov (show 0 < (F^r*Q^d)^N*C^d from
    Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos hf) (Nat.pow_pos hq))) (Nat.pow_pos hc))
  apply Nat.lt_of_mul_lt_mul_right (a := (F^r*Q^d)^N*S^N)
  calc
    _ = L^r*S^N*((B*F^N)^r*(Q^N)^d) := by ring
    _ ≤ L^r*S^N*((H^N)^r*(M*C*W^N)^d) := Nat.mul_le_mul_left _ h₁
    _ = L^r*M^d*((S*(H^r*W^d))^N*C^d) := by ring
    _ ≤ L^r*M^d*((F^r*Q^d)^N*C^d) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h₂)
    _ < S^N*((F^r*Q^d)^N*C^d) := h₃
    _ = _ := by ring

theorem get_window (N : ℕ) (hN : 67108864 ≤ N) :
    ∃ z : ℕ, 2^(z+26) ≤ N ∧ N < 2^(z+27) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases h : N < 134217728
    · exact ⟨0,hN,h⟩
    obtain ⟨z,hz,hz'⟩ := ih (N/2) (by omega) (by omega)
    refine ⟨z+1,?_,?_⟩
    · rw [show z+1+26 = z+26+1 by omega, pow_succ]
      omega
    · rw [show z+1+27 = z+27+1 by omega, pow_succ]
      omega

theorem exponential_floor (z : ℕ) : 67108864*(z+1) ≤ 2^(z+26) := by
  induction z with
  | zero => decide
  | succ z ih =>
    rw [show z+1+26 = z+26+1 by omega, pow_succ]
    omega

set_option exponentiation.threshold 40000 in
theorem overhead (N : ℕ) (hN : 67108864 ≤ N) :
    (loss (5610*N) 34848)^16 * (5610*N+1)^15 < 2^N := by
  obtain ⟨z,hz,hz'⟩ := get_window N hN
  have he := (exponential_floor z).trans hz
  have hn : 5610*N+1 ≤ 2^(z+40) := by
    rw [show z+40=z+27+13 by omega,pow_add]
    omega
  have hl : loss (5610*N) 34848 ≤ 2^(1+(2*(z+40))*34848) := by
    rw [loss,pow_add,pow_one, pow_mul]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    rw [two_mul,pow_add]
    exact le_trans (show 1 + 5610*N*(5610*N) ≤ (5610*N+1)*(5610*N+1) by
      rw [add_mul,mul_add,one_mul,mul_one];omega) (Nat.mul_le_mul hn hn)
  apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left hl 16) (Nat.pow_le_pow_left hn 15))
  rw [← pow_mul, ← pow_mul, ← pow_add]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

end West
