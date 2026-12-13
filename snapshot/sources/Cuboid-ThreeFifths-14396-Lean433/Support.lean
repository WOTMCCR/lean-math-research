import ConcreteBrick

/-! Ensure the separating family also clears a three-distinct-prime support check. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
namespace EulerBrick
namespace Comparison

theorem fifty_five (i : ℕ) : 55 ∣ (3:ℕ)^(3*(20*i+19))+2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    have a : 55 ∣ (3:ℕ)^60-1 := by decide
    have b : (3:ℕ)^60=((3:ℕ)^60-1)+1 := by decide
    have c := dvd_mul_of_dvd_right a ((3:ℕ)^(3*(20*i+19)))
    rw [show 3*(20*(i+1)+19)=3*(20*i+19)+60 by omega,pow_add,b]
    have h := Nat.dvd_add c ih
    simpa only [mul_add,mul_one,add_assoc] using h

theorem beyond_two_primes (i : ℕ) :
    let j := 20*i+19
    let N := (3:ℕ)^(5*j)*(3^(3*j)+2)
    three N ∧ prior N ∧ single N ∧ power N ∧ (∀ p : ℕ, p.Prime → p ∣ N → p^2 ≤ N) ∧
      ¬fifths N := by
  refine ⟨?_,improved_family (j:=20*i+19) (by omega)⟩
  refine ⟨3,5,11,by decide,by decide,by decide,by decide,by decide,?_⟩
  rw [mul_assoc 3 5 11]
  exact Nat.mul_dvd_mul (dvd_pow (dvd_refl _) (by omega)) (fifty_five i)

#print axioms fifty_five
#print axioms beyond_two_primes
end Comparison
end EulerBrick
