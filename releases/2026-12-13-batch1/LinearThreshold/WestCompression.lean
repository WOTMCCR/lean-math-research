module
public import WestBasics

@[expose] public section
namespace West

theorem block_tail {A B C D x y p : ℕ} (hy : 0 < y)
    (h₁ : A*y ≤ B*x) (h₂ : 2*C ≤ p*D) (h₃ : p*x^246 ≤ y^246) :
    2*(A^246*C) ≤ B^246*D := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hy (n := 246))
  calc
    _ = (A*y)^246*(2*C) := by ring
    _ ≤ (B*x)^246*(p*D) := Nat.mul_le_mul (Nat.pow_le_pow_left h₁ 246) h₂
    _ = B^246*D*(p*x^246) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h₃

set_option exponentiation.threshold 100000 in
theorem combined (x y z v w : ℕ) (hv : 0 < v)
    (h₁ : (x^11*(v*y)^15*z^327*v)*1013 ≤ ((v^33)^11*w^(15+327))*1000)
    (h₂ : 2*(x^14*z^18) ≤ 23*((v^33)^14*w^18)) :
    2*((x^170)^16*(y^246*z^5364)^15) ≤ (v^5364)^16*(w^5610)^15 := by
  have h := block_tail (by decide) h₁ h₂ (by decide +kernel)
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hv (n := 3936))
  calc
    _ = 2*((x^11*(v*y)^15*z^327*v)^246*(x^14*z^18)) := by ring
    _ ≤ _ := le_trans h (le_of_eq (by ring))

set_option exponentiation.threshold 6000 in
theorem compressed_slack :
    2 * (((41^33-40^33)^170)^16 * (41^246*894^5364)^15) ≤
       (40^5364)^16 * (935^5610)^15 := by
  exact combined (41^33-40^33) 41 894 40 935 (by decide)
    (by decide +kernel) (by decide +kernel)

end West
