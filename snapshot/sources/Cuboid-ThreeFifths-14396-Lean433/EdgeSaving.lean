import Triangle

/-! The resulting necessary condition, with all three choices of edge. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2500000
namespace PowerBound
variable {p k a b c d m : ℕ}

theorem scaled_saving {s f g e : ℕ} (hp : p.Prime) (ha : s*a = 2*(p^k*m))
    (hs : 0 < s) (hps : ¬p ∣ s) (hm : 0 < m) (hb : 0 < b) (hc : 0 < c)
    (hu : ¬ (p ∣ b ∧ p ∣ c))
    (hab : a^2 + b^2 = d^2) (hac : a^2 + c^2 = e^2)
    (hbc : b^2 + c^2 = f^2) (habc : a^2 + b^2 + c^2 = g^2) : (p^k)^4 ≤ 16*m^7 := by
  suffices ((p^k)^2)^4 ≤ 256*(m^2)^7 by
    by_contra! bad
    have e := Nat.pow_lt_pow_left bad (show 2 ≠ 0 by decide)
    nlinarith only [this,e]
  by_cases hlarge : 4*m^2 < (p^k)^2
  swap
  · have h := Nat.pow_le_pow_left (le_of_not_gt hlarge) 4
    have e : (m^2)^4 ≤ (m^2)^7 := Nat.pow_le_pow_right (pow_pos hm _) (by decide)
    nlinarith only [h,e]
  have S : Wide p (p^k) ((p^k)^2) (m^2) :=
    ⟨hp, ⟨k,rfl⟩, rfl, pow_pos hm _, hlarge⟩
  have hq : 0 < p^k := pow_pos hp.pos _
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
  apply nonoriented A B C S (Nat.mul_pos hs hb) (Nat.mul_pos hs hc)
  · rw [mul_pow, mul_pow, mul_pow, ← mul_add, hbc]
  · rintro ⟨h1,h2⟩
    exact hu ⟨(hp.dvd_mul.mp h1).resolve_left hps, (hp.dvd_mul.mp h2).resolve_left hps⟩


end PowerBound

namespace EulerBrick
variable {a b c : ℕ+} {p k m : ℕ}

theorem IsPerfectCuboid.local_power_saving (h : IsPerfectCuboid a b c)
    (hp : p.Prime) (hk : 0 < k) (ha : normalizedEdge a = p^k*m)
    (hu : ¬ (p ∣ (b : ℕ) ∧ p ∣ (c : ℕ))) : (p^k)^4 ≤ 16*m^7 := by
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
  · have hscale : 1*(a : ℕ) = 2*(p^k*m) := by omega
    exact PowerBound.scaled_saving hp hscale (by decide) hp.not_dvd_one hm
      b.2 c.2 hu hab hac hbc habc
  · rename_i hodd
    have hp2 : ¬p ∣ 2 := by
      intro hpd
      have hp_eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpd
      have hd : p ∣ p^k := dvd_pow (dvd_refl _) hk.ne'
      apply hodd
      rw [ha, ← hp_eq]
      exact dvd_mul_of_dvd_left hd _
    exact PowerBound.scaled_saving hp (congrArg (2 * ·) ha) (by decide) hp2 hm
      b.2 c.2 hu hab hac hbc habc

theorem IsPerfectCuboid.prime_power_saving (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (hp : p.Prime) (hk : 0 < k)
    (ha : normalizedEdge a = p^k*m) : (p^k)^4 ≤ 16*m^7 := by
  apply h.local_power_saving hp hk ha
  rintro ⟨hb,hc⟩
  have hdiv : p ∣ normalizedEdge a := by
    rw [ha]
    exact dvd_mul_of_dvd_left (dvd_pow (dvd_refl _) hk.ne') _
  have hpgcd := Nat.dvd_gcd (dvd_trans hdiv (normalizedEdge_dvd a)) (Nat.dvd_gcd hb hc)
  unfold Primitive at hprim
  rw [hprim] at hpgcd
  exact hp.not_dvd_one hpgcd

theorem IsPerfectCuboid.all_edge_power_saving (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (u : ℕ+) (hu : u = a ∨ u = b ∨ u = c)
    (hp : p.Prime) (hk : 0 < k) (ha : normalizedEdge u = p^k*m) : (p^k)^4 ≤ 16*m^7 := by
  rcases hu with rfl | rfl | rfl
  · exact h.prime_power_saving hprim hp hk ha
  · have h' : IsPerfectCuboid u a c := by
      simpa only [IsPerfectCuboid, IsEulerBrick, and_assoc, and_left_comm, and_comm,
        add_comm, add_left_comm, add_assoc] using h
    have hprim' : Primitive u a c := by
      simpa only [Primitive,Nat.gcd_comm,gcd_swap,Nat.gcd_assoc] using hprim
    exact h'.prime_power_saving hprim' hp hk ha
  · have h' : IsPerfectCuboid u b a := by
      simpa only [IsPerfectCuboid, IsEulerBrick, and_assoc, and_left_comm, and_comm,
        add_comm, add_left_comm, add_assoc] using h
    have hprim' : Primitive u b a := by
      simpa only [Primitive,Nat.gcd_comm,gcd_swap,Nat.gcd_assoc] using hprim
    exact h'.prime_power_saving hprim' hp hk ha


theorem IsPerfectCuboid.edge_exponent (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (u : ℕ+) (hu : u = a ∨ u = b ∨ u = c)
    (hp : p.Prime) (hk : 0 < k) (hdiv : p^k ∣ normalizedEdge u) :
    (p^k)^11 ≤ 16*(normalizedEdge u)^7 := by
  obtain ⟨m,ha⟩ := hdiv
  have b := h.all_edge_power_saving hprim u hu hp hk ha
  rw [ha,mul_pow]
  nlinarith only [Nat.mul_le_mul_left ((p^k)^7) b]

theorem IsPerfectCuboid.both (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (u : ℕ+) (hu : u = a ∨ u = b ∨ u = c)
    (hp : p.Prime) (hk : 0 < k) (ha : normalizedEdge u = p^k*m) :
    p^k ≤ m^2 ∧ (p^k)^4 ≤ 16*m^7 :=
  ⟨h.all_edge_power_bound hprim u hu hp hk ha,h.all_edge_power_saving hprim u hu hp hk ha⟩

/-- A family not excluded by q ≤ m² alone. -/
theorem separating (hprim : Primitive a b c) (j : ℕ) (hj : 7 ≤ j)
    (ha : normalizedEdge a = 3^(2*j)*(3^j+2)) :
    3^(2*j) ≤ (3^j+2 : ℕ)^2 ∧ ¬ (3 : ℕ) ∣ 3^j+2 ∧ ¬ IsPerfectCuboid a b c := by
  have eq : (3 : ℕ)^(2*j) = (3^j : ℕ)^2 := by rw [mul_comm 2,pow_mul]
  have q : 3^7 ≤ (3:ℕ)^j := Nat.pow_le_pow_right (by decide) hj
  have d : (3 : ℕ) ∣ 3^j := dvd_pow (dvd_refl _) (by omega)
  refine ⟨eq.le.trans (Nat.pow_le_pow_left (by omega) 2),?_,?_⟩
  · intro e
    have := (Nat.dvd_add_iff_right d).mpr e
    omega
  intro h
  have hb := h.prime_power_saving hprim (by decide : Nat.Prime 3) (show 0 < 2*j by omega) ha
  rw [eq,←pow_mul,show 2*4=7+1 by decide,pow_succ] at hb
  have up := Nat.pow_le_pow_left (show 3^j+2 ≤ 2*(3:ℕ)^j by omega) 7
  rw [mul_pow] at up
  have lo := Nat.mul_le_mul_left ((3^j)^7) q
  have pos := pow_pos (pow_pos (show (0:ℕ)<3 by decide) j) 7
  nlinarith only [hb,lo,up,pos]
end EulerBrick
#print axioms EulerBrick.IsPerfectCuboid.local_power_saving
#print axioms EulerBrick.IsPerfectCuboid.prime_power_saving
#print axioms EulerBrick.IsPerfectCuboid.all_edge_power_saving
#print axioms EulerBrick.IsPerfectCuboid.edge_exponent
#print axioms EulerBrick.IsPerfectCuboid.both
#print axioms EulerBrick.separating
