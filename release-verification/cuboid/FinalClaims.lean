import Support
import Early

/-! Supplemental read-back: assert the report's hypotheses and conclusions directly.
No local names for the cuboid predicates, primitive predicate, or edge normalization. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false

theorem final_claims (a b c : ℕ+)
    (hab : IsSquare (a^2 + b^2)) (hac : IsSquare (a^2 + c^2))
    (hbc : IsSquare (b^2 + c^2)) (habc : IsSquare (a^2 + b^2 + c^2))
    (prim : Nat.gcd (a:ℕ) (Nat.gcd (b:ℕ) (c:ℕ)) = 1)
    (u : ℕ+) (hu : u = a ∨ u = b ∨ u = c) :
    let N : ℕ := if 2 ∣ (u:ℕ) then (u:ℕ) / 2 else (u:ℕ)
    (∀ q k : ℕ, q.Prime → 0 < k → q^k ∣ N → (q^k)^10 ≤ 32*N^6) ∧
    (∀ p m : ℕ, p.Prime → N=p*m → m<p →
      14396 ≤ m ∧ 293088164 ≤ N ∧ p=Nat.sqrt (2*m^2) ∧
      0 < 2*m^2-p^2 ∧ 2*m^2-p^2 < m ∧ 512^2*(2*m^2-p^2)<m^2 ∧
      (2*m^2-p^2)^27 < 2^40*m^26 ∧
      (∀ q j : ℕ, q.Prime → 0<j → q^j ∣ m → (q^j)^26 ≤ 4096*m^14)) := by
  have h : EulerBrick.IsPerfectCuboid a b c := ⟨⟨hab,hac,hbc⟩,habc⟩
  refine ⟨fun _ _ hp hk d => h.power_three_fifths prim u hu hp hk d, ?_⟩
  intro p m hp ha hm
  obtain ⟨hm₀,hn⟩ := h.no_early_exception prim u hu hp ha hm
  obtain ⟨_,e,v,w,x,y⟩ := h.precise_prime prim u hu hp ha hm
  exact ⟨hm₀,hn,e,v,w,x,y,h.cofactor_seven_thirteenths prim u hu hp ha hm⟩

#print axioms final_claims
#print axioms EulerBrick.Comparison.beyond_two_primes
#print axioms EulerBrick.Comparison.improved_concrete
