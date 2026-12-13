import PrimeFactor

/-! The prime divisor bound on the normalised edges. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000
namespace PowerBound
variable {p a b c d m : ℕ}

theorem scaled_prime {s f g e : ℕ} (hp : p.Prime) (ha : s*a = 2*(p*m))
    (hs : 0 < s) (hps : ¬p ∣ s) (hm : 0 < m) (hb : 0 < b) (hc : 0 < c)
    (hu : ¬ (p ∣ b ∧ p ∣ c))
    (hab : a^2 + b^2 = d^2) (hac : a^2 + c^2 = e^2)
    (hbc : b^2 + c^2 = f^2) (habc : a^2 + b^2 + c^2 = g^2) : p^2 < 2*m^2 := by
  by_contra! hlarge
  have S : PrimeCase p (p^2) (m^2) := ⟨hp,rfl,pow_pos hm _,hlarge⟩
  have hq := hp.pos
  have hf : 0 < f := by
    by_contra! hz
    rw [show f = 0 by omega] at hbc
    have := pow_pos hb 2
    norm_num at hbc
    omega
  have hag : a^2 + f^2 = g^2 := by rw [← hbc, ← add_assoc, habc]
  obtain ⟨A⟩ := scaled_pair ha hs hb hq hm hab
  obtain ⟨B⟩ := scaled_pair ha hs hc hq hm hac
  obtain ⟨C⟩ := scaled_pair ha hs hf hq hm hag
  apply no_large_prime S A B C (Nat.mul_pos hs hb) (Nat.mul_pos hs hc)
  · rw [mul_pow, mul_pow, mul_pow, ← mul_add, hbc]
  · rintro ⟨h1,h2⟩
    exact hu ⟨(hp.dvd_mul.mp h1).resolve_left hps, (hp.dvd_mul.mp h2).resolve_left hps⟩


end PowerBound

namespace EulerBrick
variable {a b c : ℕ+} {p m : ℕ}

theorem IsPerfectCuboid.local_prime_cap (h : IsPerfectCuboid a b c)
    (hp : p.Prime) (ha : normalizedEdge a = p*m)
    (hu : ¬ (p ∣ (b : ℕ) ∧ p ∣ (c : ℕ))) : p^2 < 2*m^2 := by
  have hm : 0 < m := by
    have := normalizedEdge_pos a
    rw [ha] at this
    by_contra! hh
    rw [show m = 0 by omega, mul_zero] at this
    omega
  simp only [IsPerfectCuboid,IsEulerBrick,squareNat,PNat.add_coe,PNat.pow_coe] at h
  obtain ⟨⟨⟨d,hab⟩,⟨e,hac⟩,⟨f,hbc⟩⟩,⟨g,habc⟩⟩ := h
  unfold normalizedEdge at ha
  split at ha
  · have hscale : 1*(a : ℕ) = 2*(p*m) := by omega
    exact PowerBound.scaled_prime hp hscale (by decide) hp.not_dvd_one hm
      b.2 c.2 hu hab hac hbc habc
  · rename_i hodd
    have hp2 : ¬p ∣ 2 := by
      intro hpd
      have hp_eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpd
      have hd : p ∣ p := dvd_refl _
      apply hodd
      rw [ha, ← hp_eq]
      exact dvd_mul_of_dvd_left hd _
    exact PowerBound.scaled_prime hp (congrArg (2 * ·) ha) (by decide) hp2 hm
      b.2 c.2 hu hab hac hbc habc

theorem IsPerfectCuboid.prime_cap (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (hp : p.Prime)
    (ha : normalizedEdge a = p*m) : p^2 < 2*m^2 := by
  apply h.local_prime_cap hp ha
  rintro ⟨hb,hc⟩
  have hdiv : p ∣ normalizedEdge a := by
    rw [ha]
    exact dvd_mul_of_dvd_left (dvd_refl _) _
  have hpgcd := Nat.dvd_gcd (dvd_trans hdiv (normalizedEdge_dvd a)) (Nat.dvd_gcd hb hc)
  unfold Primitive at hprim
  rw [hprim] at hpgcd
  exact hp.not_dvd_one hpgcd

theorem IsPerfectCuboid.all_edge_prime_cap (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (u : ℕ+) (hu : u = a ∨ u = b ∨ u = c)
    (hp : p.Prime) (ha : normalizedEdge u = p*m) : p^2 < 2*m^2 := by
  rcases hu with rfl | rfl | rfl
  · exact h.prime_cap hprim hp ha
  · have h' : IsPerfectCuboid u a c := by
      simpa only [IsPerfectCuboid, IsEulerBrick, and_assoc, and_left_comm, and_comm,
        add_comm, add_left_comm, add_assoc] using h
    have hprim' : Primitive u a c := by
      simpa only [Primitive,Nat.gcd_comm,gcd_swap,Nat.gcd_assoc] using hprim
    exact h'.prime_cap hprim' hp ha
  · have h' : IsPerfectCuboid u b a := by
      simpa only [IsPerfectCuboid, IsEulerBrick, and_assoc, and_left_comm, and_comm,
        add_comm, add_left_comm, add_assoc] using h
    have hprim' : Primitive u b a := by
      simpa only [Primitive,Nat.gcd_comm,gcd_swap,Nat.gcd_assoc] using hprim
    exact h'.prime_cap hprim' hp ha


theorem IsPerfectCuboid.root_cap (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (u : ℕ+) (hu : u = a ∨ u = b ∨ u = c)
    (hp : p.Prime) (hd : p ∣ normalizedEdge u) :
    p^4 < 2*(normalizedEdge u)^2 := by
  obtain ⟨m,ha⟩ := hd
  have b := h.all_edge_prime_cap hprim u hu hp ha
  rw [ha,mul_pow]
  nlinarith only [Nat.mul_lt_mul_of_pos_left b (pow_pos hp.pos 2)]

theorem IsPerfectCuboid.factor_profile (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (u : ℕ+) (hu : u = a ∨ u = b ∨ u = c)
    (hp : p.Prime) {k : ℕ} (hk : 0 < k) (hd : p^k ∣ normalizedEdge u) :
    p^4 < 2*(normalizedEdge u)^2 ∧ (p^k)^3 ≤ (normalizedEdge u)^2 ∧
    (p^k)^11 ≤ 16*(normalizedEdge u)^7 := by
  refine ⟨h.root_cap hprim u hu hp (dvd_trans (dvd_pow (dvd_refl _) hk.ne') hd),?_,
    h.edge_exponent hprim u hu hp hk hd⟩
  obtain ⟨m,ha⟩ := hd
  have b := h.all_edge_power_bound hprim u hu hp hk ha
  rw [ha,mul_pow]
  nlinarith only [Nat.mul_le_mul_left ((p^k)^2) b]

end EulerBrick
#print axioms EulerBrick.IsPerfectCuboid.all_edge_prime_cap
#print axioms EulerBrick.IsPerfectCuboid.root_cap
#print axioms EulerBrick.IsPerfectCuboid.factor_profile
