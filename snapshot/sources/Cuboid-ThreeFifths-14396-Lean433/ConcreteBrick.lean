import Distinction

/-! An actual primitive Euler brick separated by the 3/5 estimate.
All its ordinary prime divisors are small. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000
namespace EulerBrick
namespace Comparison
variable {p k n : ℕ}

theorem second_bounded (hp : p.Prime) (hn : n=5491 ∨ n=20790 ∨ n=23256)
    (hd : p^k ∣ n) : p^k≤289 := by
  rcases hn with rfl|rfl|rfl
  · rcases split (a:=289) (b:=19) hp (by decide) hd with h|h
    · exact Nat.le_of_dvd (by decide) h
    exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  · rcases split (a:=270) (b:=77) hp (by decide) hd with h|h
    · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
    exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  rcases split (a:=72) (b:=323) hp (by decide) hd with h|h
  · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  rcases split (a:=17) (b:=19) hp (by decide) h with g|g
  · exact (Nat.le_of_dvd (by decide) g).trans (by decide)
  exact (Nat.le_of_dvd (by decide) g).trans (by decide)

theorem primes_small (hp : p.Prime) (hn : n=5491 ∨ n=20790 ∨ n=23256)
    (hd : p ∣ n) : p≤72 := by
  rcases hn with rfl|rfl|rfl
  · rcases hp.dvd_mul.mp (show p ∣ 17^2*19 from hd) with h|h
    · exact (Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h)).trans (by decide)
    exact (Nat.le_of_dvd (by decide) h).trans (by decide)
  · rcases hp.dvd_mul.mp (show p ∣ 270*77 from hd) with h|h
    · rcases hp.dvd_mul.mp (show p ∣ 27*10 from h) with a|a
      · exact (Nat.le_of_dvd (by decide) a).trans (by decide)
      exact (Nat.le_of_dvd (by decide) a).trans (by decide)
    rcases hp.dvd_mul.mp (show p ∣ 7*11 from h) with a|a
    · exact (Nat.le_of_dvd (by decide) a).trans (by decide)
    exact (Nat.le_of_dvd (by decide) a).trans (by decide)
  rcases hp.dvd_mul.mp (show p ∣ 72*323 from hd) with h|h
  · exact Nat.le_of_dvd (by decide) h
  rcases hp.dvd_mul.mp (show p ∣ 17*19 from h) with a|a
  · exact (Nat.le_of_dvd (by decide) a).trans (by decide)
  exact (Nat.le_of_dvd (by decide) a).trans (by decide)

theorem first_survives (hn : n=5491 ∨ n=20790 ∨ n=23256) :
    prior n ∧ power n ∧ (∀ p : ℕ, p.Prime → p ∣ n → p^2≤n) := by
  have lo : 5491 ≤ n := by omega
  refine ⟨?_,?_,?_⟩
  · intro p k hp _ hd
    exact (Nat.pow_le_pow_left (second_bounded hp hn hd) 3).trans
      ((show 289^3 ≤ 5491^2 by decide).trans (Nat.pow_le_pow_left lo 2))
  · intro p k hp _ hd
    exact (Nat.pow_le_pow_left (second_bounded hp hn hd) 11).trans
      ((show 289^11 ≤ 16*5491^7 by decide).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left lo 7)))
  intro p hp hd
  exact (Nat.pow_le_pow_left (primes_small hp hn hd) 2).trans
    ((show 72^2 ≤ 5491 by decide).trans lo)

theorem rejects_5491 : ¬fifths 5491 := fun h =>
  (show ¬((17^2)^10 ≤ 32*(5491:ℕ)^6) by decide) (h 17 2 (by decide) (by decide) (by decide))

theorem no_5491 {x y z : ℕ+} (prim : Primitive x y z) (eq : normalizedEdge x = 5491) :
    ¬ IsPerfectCuboid x y z := by
  intro h
  apply rejects_5491
  rw [←eq]
  exact fun _ _ hp hk hd => h.power_three_fifths prim x (.inl rfl) hp hk hd

theorem improved_concrete :
    IsEulerBrick 5491 41580 46512 ∧ Primitive 5491 41580 46512 ∧
    (∀ u : ℕ+, u=5491 ∨ u=41580 ∨ u=46512 →
       prior (normalizedEdge u) ∧ power (normalizedEdge u) ∧
       (∀ p : ℕ, p.Prime → p ∣ normalizedEdge u → p^2≤normalizedEdge u)) ∧
    ¬fifths (normalizedEdge 5491) ∧ ¬ IsPerfectCuboid 5491 41580 46512 := by
  have pr : Primitive 5491 41580 46512 := by unfold Primitive;decide
  refine ⟨?_,pr,?_,rejects_5491,no_5491 pr rfl⟩
  · simp only [IsEulerBrick,squareNat,PNat.add_coe,PNat.pow_coe,PNat.val_ofNat]
    exact ⟨⟨41941,by decide⟩,⟨46835,by decide⟩,⟨62388,by decide⟩⟩
  rintro u (rfl|rfl|rfl) <;> apply first_survives <;> decide

#print axioms first_survives
#print axioms no_5491
#print axioms improved_concrete
end Comparison
end EulerBrick
