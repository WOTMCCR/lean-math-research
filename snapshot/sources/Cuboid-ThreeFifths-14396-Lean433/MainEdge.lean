import MainTriangle

/-! The resulting necessary condition, with all three choices of edge. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2500000
namespace PowerBound
variable {p k a b c d m : ℕ}

theorem scaled_full {s f g e : ℕ} (hp : p.Prime) (cp : ¬p ∣ m) (ha : s*a = 2*(p^k*m))
    (hs : 0 < s) (hps : ¬p ∣ s) (hm : 0 < m) (hb : 0 < b) (hc : 0 < c)
    (hu : ¬ (p ∣ b ∧ p ∣ c))
    (hab : a^2 + b^2 = d^2) (hac : a^2 + c^2 = e^2)
    (hbc : b^2 + c^2 = f^2) (habc : a^2 + b^2 + c^2 = g^2) : (p^k)^4 ≤ 32*m^6 := by
  suffices ((p^k)^2)^2 ≤ 32*(m^2)^3 by
    rw [←pow_mul (p^k),←pow_mul m] at this
    exact this
  by_cases hlarge : 4*m^2 < (p^k)^2
  swap
  · have h := Nat.pow_le_pow_left (le_of_not_gt hlarge) 2
    have e : (m^2)^2 ≤ (m^2)^3 := Nat.pow_le_pow_right (pow_pos hm _) (by decide)
    nlinarith only [h,e,Nat.zero_le ((m^2)^3)]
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
  have cn := (S.coprime cp).pow_right 2
  apply Sharper.nonoriented A B C S cn (Nat.mul_pos hs hb) (Nat.mul_pos hs hc)
  · rw [mul_pow, mul_pow, mul_pow, ← mul_add, hbc]
  · rintro ⟨h1,h2⟩
    exact hu ⟨(hp.dvd_mul.mp h1).resolve_left hps, (hp.dvd_mul.mp h2).resolve_left hps⟩


theorem scaled_three_fifths {s f g e : ℕ} (hp : p.Prime) (ha : s*a = 2*(p^k*m))
    (hs : 0 < s) (hps : ¬p ∣ s) (hm : 0 < m) (hb : 0 < b) (hc : 0 < c)
    (hu : ¬ (p ∣ b ∧ p ∣ c))
    (hab : a^2 + b^2 = d^2) (hac : a^2 + c^2 = e^2)
    (hbc : b^2 + c^2 = f^2) (habc : a^2 + b^2 + c^2 = g^2) : (p^k)^4 ≤ 32*m^6 := by
  induction m using Nat.strong_induction_on generalizing k with
  | h m ih =>
    by_cases d : p ∣ m
    · obtain ⟨n,ne⟩ := d
      have np : 0<n := by
        by_contra! z
        rw [ne,show n=0 by omega,mul_zero] at hm
        omega
      have nm : n<m := by
        rw [ne]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt np
      have ha' : s*a=2*(p^(k+1)*n) := by rw [ha,ne,pow_succ,mul_assoc (p^k)]
      have lo := ih n nm ha' np
      have b1 := Nat.pow_le_pow_left (Nat.pow_le_pow_right hp.pos (show k≤k+1 by omega)) 4
      exact (b1.trans lo).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left nm.le 6))
    exact scaled_full hp d ha hs hps hm hb hc hu hab hac hbc habc

#print axioms scaled_full
#print axioms scaled_three_fifths
end PowerBound

namespace EulerBrick
variable {a b c : ℕ+} {p k m : ℕ}

theorem IsPerfectCuboid.local_three_fifths (h : IsPerfectCuboid a b c)
    (hp : p.Prime) (hk : 0 < k) (ha : normalizedEdge a = p^k*m)
    (hu : ¬ (p ∣ (b : ℕ) ∧ p ∣ (c : ℕ))) : (p^k)^4 ≤ 32*m^6 := by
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
    exact PowerBound.scaled_three_fifths hp hscale (by decide) hp.not_dvd_one hm
      b.2 c.2 hu hab hac hbc habc
  · rename_i hodd
    have hp2 : ¬p ∣ 2 := by
      intro hpd
      have hp_eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpd
      have hd : p ∣ p^k := dvd_pow (dvd_refl _) hk.ne'
      apply hodd
      rw [ha, ← hp_eq]
      exact dvd_mul_of_dvd_left hd _
    exact PowerBound.scaled_three_fifths hp (congrArg (2 * ·) ha) (by decide) hp2 hm
      b.2 c.2 hu hab hac hbc habc

theorem IsPerfectCuboid.prime_three_fifths (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (hp : p.Prime) (hk : 0 < k)
    (ha : normalizedEdge a = p^k*m) : (p^k)^4 ≤ 32*m^6 := by
  apply h.local_three_fifths hp hk ha
  rintro ⟨hb,hc⟩
  have hdiv : p ∣ normalizedEdge a := by
    rw [ha]
    exact dvd_mul_of_dvd_left (dvd_pow (dvd_refl _) hk.ne') _
  have hpgcd := Nat.dvd_gcd (dvd_trans hdiv (normalizedEdge_dvd a)) (Nat.dvd_gcd hb hc)
  unfold Primitive at hprim
  rw [hprim] at hpgcd
  exact hp.not_dvd_one hpgcd

theorem IsPerfectCuboid.all_edge_three_fifths (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (u : ℕ+) (hu : u = a ∨ u = b ∨ u = c)
    (hp : p.Prime) (hk : 0 < k) (ha : normalizedEdge u = p^k*m) : (p^k)^4 ≤ 32*m^6 := by
  rcases hu with rfl | rfl | rfl
  · exact h.prime_three_fifths hprim hp hk ha
  · have h' : IsPerfectCuboid u a c := by
      simpa only [IsPerfectCuboid, IsEulerBrick, and_assoc, and_left_comm, and_comm,
        add_comm, add_left_comm, add_assoc] using h
    have hprim' : Primitive u a c := by
      simpa only [Primitive,Nat.gcd_comm,gcd_swap,Nat.gcd_assoc] using hprim
    exact h'.prime_three_fifths hprim' hp hk ha
  · have h' : IsPerfectCuboid u b a := by
      simpa only [IsPerfectCuboid, IsEulerBrick, and_assoc, and_left_comm, and_comm,
        add_comm, add_left_comm, add_assoc] using h
    have hprim' : Primitive u b a := by
      simpa only [Primitive,Nat.gcd_comm,gcd_swap,Nat.gcd_assoc] using hprim
    exact h'.prime_three_fifths hprim' hp hk ha


theorem IsPerfectCuboid.power_three_fifths (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (u : ℕ+) (hu : u = a ∨ u = b ∨ u = c)
    (hp : p.Prime) (hk : 0 < k) (hdiv : p^k ∣ normalizedEdge u) :
    (p^k)^10 ≤ 32*(normalizedEdge u)^6 := by
  obtain ⟨m,ha⟩ := hdiv
  have b := h.all_edge_three_fifths hprim u hu hp hk ha
  rw [ha,mul_pow]
  nlinarith only [Nat.mul_le_mul_left ((p^k)^6) b]

theorem IsPerfectCuboid.power_fifth (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (u : ℕ+) (hu : u = a ∨ u = b ∨ u = c)
    (hp : p.Prime) (hk : 0 < k) (hdiv : p^k ∣ normalizedEdge u) :
    (p^k)^5 ≤ 6*(normalizedEdge u)^3 := by
  have a := h.power_three_fifths hprim u hu hp hk hdiv
  by_contra! b
  nlinarith only [a,Nat.pow_lt_pow_left b (show 2 ≠ 0 by decide),Nat.zero_le ((normalizedEdge u)^6)]

end EulerBrick
#print axioms EulerBrick.IsPerfectCuboid.local_three_fifths
#print axioms EulerBrick.IsPerfectCuboid.all_edge_three_fifths
#print axioms EulerBrick.IsPerfectCuboid.power_three_fifths
#print axioms EulerBrick.IsPerfectCuboid.power_fifth
