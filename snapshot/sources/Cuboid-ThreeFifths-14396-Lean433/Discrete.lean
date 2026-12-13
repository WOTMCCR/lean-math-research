import RungeTwo
import Mathlib.Data.Nat.Sqrt

/-! Every prime dividing the normalised length N=pm either has p≤m,
or is the single possible value floor(√2 m). -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000
namespace PowerBound
variable {p a b c d m : ℕ}

structure Exception (p m : ℕ) : Prop where
  above : m < p
  below : p^2 < 2*m^2
  model : ∃ s t u, Wedge (m^2) (2*m^2-p^2) s t u

theorem Exception.floor (K : Exception p m) : p = Nat.sqrt (2*m^2) := by
  obtain ⟨s,t,u,w⟩ := K.model
  have lim : 2*(2*m^2-p^2)^2 < 7*m^2 := w.interval
  have low := K.below
  have lt : 2*m^2-p^2 < 2*m := by
    by_contra! h
    nlinarith only [lim,Nat.pow_le_pow_left h 2,Nat.zero_le (m^2)]
  apply Nat.eq_sqrt'.mpr
  refine ⟨low.le,?_⟩
  have := K.above
  rw [show (p+1)^2=p^2+2*p+1 by ring]
  omega

theorem scaled_exception {s f g e : ℕ} (hp : p.Prime) (ha : s*a = 2*(p*m))
    (hs : 0 < s) (hps : ¬p ∣ s) (hm : 0 < m) (hb : 0 < b) (hc : 0 < c)
    (hu : ¬ (p ∣ b ∧ p ∣ c))
    (hab : a^2 + b^2 = d^2) (hac : a^2 + c^2 = e^2)
    (hbc : b^2 + c^2 = f^2) (habc : a^2 + b^2 + c^2 = g^2) : p ≤ m ∨ PowerBound.Exception p m := by
  by_cases le : p ≤ m
  · exact .inl le
  have high := Nat.lt_of_not_ge le
  have S : Near p (p^2) (m^2) := ⟨hp,rfl,pow_pos hm _,Nat.pow_lt_pow_left high (by decide)⟩
  have cp : (m^2).Coprime (p^2) := by
    have c : p.Coprime m := hp.coprime_iff_not_dvd.mpr (fun h => le (Nat.le_of_dvd hm h))
    exact (c.symm.pow_left 2).pow_right 2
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
  have eq : (s*b)^2+(s*c)^2=(s*f)^2 := by rw [mul_pow, mul_pow, mul_pow, ← mul_add, hbc]
  have un : ¬(p ∣ s*b ∧ p ∣ s*c) := by
    rintro ⟨h1,h2⟩
    exact hu ⟨(hp.dvd_mul.mp h1).resolve_left hps, (hp.dvd_mul.mp h2).resolve_left hps⟩
  have res : (p^2) < 2*m^2 ∧ ∃ v w u, Wedge (m^2) (2*m^2-p^2) v w u := by
    rcases le_total (s*b) (s*c) with h|h
    · exact wedge_of_pairs S cp A B C (Nat.mul_pos hs hb) (Nat.mul_pos hs hc) h eq un
    exact wedge_of_pairs S cp B A C (Nat.mul_pos hs hc) (Nat.mul_pos hs hb) h
      ((add_comm ..).trans eq) (fun z => un z.symm)
  exact .inr ⟨high,res.1,res.2⟩


end PowerBound

namespace EulerBrick
variable {a b c : ℕ+} {p m : ℕ}

theorem IsPerfectCuboid.local_prime_alternative (h : IsPerfectCuboid a b c)
    (hp : p.Prime) (ha : normalizedEdge a = p*m)
    (hu : ¬ (p ∣ (b : ℕ) ∧ p ∣ (c : ℕ))) : p ≤ m ∨ PowerBound.Exception p m := by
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
    exact PowerBound.scaled_exception hp hscale (by decide) hp.not_dvd_one hm
      b.2 c.2 hu hab hac hbc habc
  · rename_i hodd
    have hp2 : ¬p ∣ 2 := by
      intro hpd
      have hp_eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpd
      have hd : p ∣ p := dvd_refl _
      apply hodd
      rw [ha, ← hp_eq]
      exact dvd_mul_of_dvd_left hd _
    exact PowerBound.scaled_exception hp (congrArg (2 * ·) ha) (by decide) hp2 hm
      b.2 c.2 hu hab hac hbc habc

theorem IsPerfectCuboid.prime_alternative (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (hp : p.Prime)
    (ha : normalizedEdge a = p*m) : p ≤ m ∨ PowerBound.Exception p m := by
  apply h.local_prime_alternative hp ha
  rintro ⟨hb,hc⟩
  have hdiv : p ∣ normalizedEdge a := by
    rw [ha]
    exact dvd_mul_of_dvd_left (dvd_refl _) _
  have hpgcd := Nat.dvd_gcd (dvd_trans hdiv (normalizedEdge_dvd a)) (Nat.dvd_gcd hb hc)
  unfold Primitive at hprim
  rw [hprim] at hpgcd
  exact hp.not_dvd_one hpgcd

theorem IsPerfectCuboid.all_edge_prime_alternative (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (u : ℕ+) (hu : u = a ∨ u = b ∨ u = c)
    (hp : p.Prime) (ha : normalizedEdge u = p*m) : p ≤ m ∨ PowerBound.Exception p m := by
  rcases hu with rfl | rfl | rfl
  · exact h.prime_alternative hprim hp ha
  · have h' : IsPerfectCuboid u a c := by
      simpa only [IsPerfectCuboid, IsEulerBrick, and_assoc, and_left_comm, and_comm,
        add_comm, add_left_comm, add_assoc] using h
    have hprim' : Primitive u a c := by
      simpa only [Primitive,Nat.gcd_comm,gcd_swap,Nat.gcd_assoc] using hprim
    exact h'.prime_alternative hprim' hp ha
  · have h' : IsPerfectCuboid u b a := by
      simpa only [IsPerfectCuboid, IsEulerBrick, and_assoc, and_left_comm, and_comm,
        add_comm, add_left_comm, add_assoc] using h
    have hprim' : Primitive u b a := by
      simpa only [Primitive,Nat.gcd_comm,gcd_swap,Nat.gcd_assoc] using hprim
    exact h'.prime_alternative hprim' hp ha


theorem IsPerfectCuboid.prime_floor (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (u : ℕ+) (hu : u = a ∨ u = b ∨ u = c)
    (hp : p.Prime) (ha : normalizedEdge u = p*m) :
    p ≤ m ∨ (p^2 < 2*m^2 ∧ p = Nat.sqrt (2*m^2)) := by
  rcases h.all_edge_prime_alternative hprim u hu hp ha with h|e
  · exact .inl h
  exact .inr ⟨e.below,e.floor⟩

end EulerBrick
#print axioms PowerBound.Exception.floor
#print axioms EulerBrick.IsPerfectCuboid.all_edge_prime_alternative
#print axioms EulerBrick.IsPerfectCuboid.prime_floor
