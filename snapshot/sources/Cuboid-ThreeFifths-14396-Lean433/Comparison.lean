import PrimeCap

/-! The two new filters are different. Exhibit both directions, including
an actual primitive Euler brick with three distinct primes on each edge. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2500000

namespace EulerBrick
namespace Comparison
variable {p a b n k : ℕ}

def prior (N : ℕ) : Prop :=
  ∀ (p k : ℕ), p.Prime → 0 < k → p^k ∣ N → (p^k)^3 ≤ N^2
def single (N : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ N → p^4 < 2*N^2
def power (N : ℕ) : Prop :=
  ∀ (p k : ℕ), p.Prime → 0 < k → p^k ∣ N → (p^k)^11 ≤ 16*N^7

theorem split (hp : p.Prime) (cop : a.Coprime b) (h : p^k ∣ a*b) :
    p^k ∣ a ∨ p^k ∣ b := by
  by_cases pa : p ∣ a
  · have n : ¬ p ∣ b := fun pb => hp.not_dvd_one (cop ▸ Nat.dvd_gcd pa pb)
    exact .inl ((hp.coprime_pow_of_not_dvd n).symm.dvd_of_dvd_mul_right h)
  exact .inr ((hp.coprime_pow_of_not_dvd pa).symm.dvd_of_dvd_mul_left h)

theorem bounded (hp : p.Prime) (hn : n=2163 ∨ n=7920 ∨ n=18550)
    (hd : p^k ∣ n) : p^k ≤ 103 := by
  rcases hn with rfl|rfl|rfl
  · rcases split (a:=21) (b:=103) hp (by decide) hd with h|h
    · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
    exact Nat.le_of_dvd (by decide) h
  · rcases split (a:=16) (b:=495) hp (by decide) hd with h|h
    · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
    rcases split (a:=9) (b:=55) hp (by decide) h with e|e
    · exact (Nat.le_of_dvd (by decide) e).trans (by decide)
    exact (Nat.le_of_dvd (by decide) e).trans (by decide)
  rcases split (a:=350) (b:=53) hp (by decide) hd with h|h
  · rcases split (a:=50) (b:=7) hp (by decide) h with e|e
    · exact (Nat.le_of_dvd (by decide) e).trans (by decide)
    exact (Nat.le_of_dvd (by decide) e).trans (by decide)
  exact (Nat.le_of_dvd (by decide) h).trans (by decide)

theorem survives (hn : n=2163 ∨ n=7920 ∨ n=18550) : prior n ∧ power n := by
  have lo : 2163 ≤ n := by omega
  constructor
  · intro p k hp _ hd
    exact (Nat.pow_le_pow_left (bounded hp hn hd) 3).trans
      ((show 103^3 ≤ 2163^2 by decide).trans (Nat.pow_le_pow_left lo 2))
  intro p k hp _ hd
  exact (Nat.pow_le_pow_left (bounded hp hn hd) 11).trans
    ((show 103^11 ≤ 16*2163^7 by decide).trans (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left lo 7)))

def three (N : ℕ) : Prop := ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧ p*q*r ∣ N

theorem rejects : ¬single 2163 := fun h =>
  (show ¬ (103^4 < 2*(2163:ℕ)^2) by decide) (h 103 (by decide) (by decide))

theorem no_2163 {x y z : ℕ+} (prim : Primitive x y z) (eq : normalizedEdge x = 2163) :
    ¬ IsPerfectCuboid x y z := by
  intro h
  apply rejects
  rw [←eq]
  exact fun _ hp hd => h.root_cap prim x (.inl rfl) hp hd

theorem concrete :
    IsEulerBrick 2163 15840 37100 ∧ Primitive 2163 15840 37100 ∧
    three 2163 ∧ three 15840 ∧ three 37100 ∧
    (∀ u : ℕ+, u=2163 ∨ u=15840 ∨ u=37100 →
       prior (normalizedEdge u) ∧ power (normalizedEdge u)) ∧
    ¬single (normalizedEdge 2163) ∧ ¬ IsPerfectCuboid 2163 15840 37100 := by
  have pr : Primitive 2163 15840 37100 := by unfold Primitive;decide
  refine ⟨?_,pr,?_,?_,?_,?_,rejects,no_2163 pr rfl⟩
  · simp only [IsEulerBrick,squareNat,PNat.add_coe,PNat.pow_coe,PNat.val_ofNat]
    exact ⟨⟨15987,by decide⟩,⟨37163,by decide⟩,⟨40340,by decide⟩⟩
  · exact ⟨3,7,103,by decide⟩
  · exact ⟨2,3,5,by decide⟩
  · exact ⟨2,5,7,by decide⟩
  rintro u (rfl|rfl|rfl) <;> apply survives <;> decide

theorem family {j : ℕ} (hj : 7 ≤ j) :
    let N := (3:ℕ)^(2*j)*(3^j+2)
    prior N ∧ single N ∧ ¬power N := by
  let q := (3:ℕ)^(2*j)
  let m := (3:ℕ)^j+2
  have eq : q = (3^j:ℕ)^2 := by unfold q;rw [mul_comm 2,pow_mul]
  have lo : 3^7 ≤ (3:ℕ)^j := Nat.pow_le_pow_right (by decide) hj
  have pos : 0 < m := by unfold m;omega
  have qpos : 0 < q := pow_pos (by decide) _
  have le : m ≤ q := by rw [eq];unfold m;nlinarith
  have cap : q ≤ m^2 := by rw [eq];apply Nat.pow_le_pow_left;unfold m;omega
  have nm : ¬(3:ℕ) ∣ m := by
    have d : (3:ℕ) ∣ 3^j := dvd_pow (dvd_refl _) (by omega)
    unfold m
    omega
  have cop : q.Coprime m :=
    (Nat.prime_three.coprime_pow_of_not_dvd nm).symm
  change prior (q*m) ∧ single (q*m) ∧ ¬power (q*m)
  refine ⟨?_,?_,?_⟩
  · intro p k hp _ hd
    have bound : p^k ≤ q := (split hp cop hd).elim (Nat.le_of_dvd qpos)
      (fun e => (Nat.le_of_dvd pos e).trans le)
    apply (Nat.pow_le_pow_left bound 3).trans
    rw [mul_pow]
    nlinarith only [Nat.mul_le_mul_left (q^2) cap]
  · intro p hp hd
    have pm : p ≤ m := by
      rcases hp.dvd_mul.mp hd with a|b
      · have e := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow a)
        unfold m;omega
      exact Nat.le_of_dvd pos b
    apply lt_of_le_of_lt (Nat.pow_le_pow_left pm 4)
    rw [mul_pow]
    nlinarith only [Nat.mul_le_mul_right (m^2) (Nat.pow_le_pow_left le 2),pow_pos pos 4]
  intro h
  have b : q^11 ≤ 16*(q*m)^7 := h 3 (2*j) Nat.prime_three (by omega) (Nat.dvd_mul_right _ _)
  have bad : q^4 ≤ 16*m^7 := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos qpos 7)
    rw [mul_pow] at b
    nlinarith only [b]
  rw [eq,←pow_mul,show 2*4=7+1 by decide,pow_succ] at bad
  have up := Nat.pow_le_pow_left (show m ≤ 2*(3:ℕ)^j by unfold m;omega) 7
  rw [mul_pow] at up
  nlinarith only [bad,Nat.mul_le_mul_left ((3^j)^7) lo,up,
    pow_pos (pow_pos (show (0:ℕ)<3 by decide) j) 7]

#print axioms no_2163
#print axioms concrete
#print axioms family
end Comparison
end EulerBrick
