import Cover

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace PerfectCuboid.BrickPrimePower

open PrimeBrick

variable {p m s : ℕ}

theorem BrickEq.base_bound (hp : p.Prime) (hm : 0 < m) (hs : 0 < s)
    (h : BrickEq p m s) : 1333 ≤ p^m := by
  have hodd := hp.odd_of_ne_two (by rintro rfl; exact BrickEq.not_two hm hs h)
  have hmin := Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ m)
  rw [pow_one] at hmin
  have hp2 := hp.two_le
  obtain ⟨j,hj⟩ := (hodd.pow : Odd (p^m))
  by_contra! hlt
  obtain ⟨t,q,e,cert⟩ := Cert.covered (j-1) (by omega) (by omega)
  rw [show 2*(j-1)+3 = p^m by omega] at cert
  exact h.no_cert hp hm hs cert

theorem BrickEq.trillion (hp : p.Prime) (hm : 0 < m) (hs : 0 < s)
    (h : BrickEq p m s) : 1000000000000*m < s := by
  have hpow := Nat.pow_le_pow_left (h.base_bound hp hm hs) 2
  rw [← pow_mul, Nat.mul_comm m 2] at hpow
  have hpow2 := Nat.pow_le_pow_left hpow 2
  obtain ⟨v,hv,_,hs'⟩ := h.rigid hp hm hs
  rw [hv, Nat.mul_comm m v]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hm

#print axioms BrickEq.base_bound
#print axioms BrickEq.trillion

end PerfectCuboid.BrickPrimePower

namespace EulerBrick

variable {a b c : ℕ+} {p k : ℕ}

theorem IsEulerBrick.power_edge_large (h : IsEulerBrick a b c)
    (hp : p.Prime) (he : (a : ℕ) = p^k) : 1000000000000 < k := by
  obtain ⟨_, i, m, s, hk, hm, hs, _, hq⟩ := h.power_edge_condition hp he
  have h1 := hq.trillion hp hm hs
  omega

theorem IsEulerBrick.no_small_power (h : IsEulerBrick a b c)
    (u : ℕ+) (hu : u=a ∨ u=b ∨ u=c) (hp : p.Prime) (hk : k ≤ 1000000000000) :
    (u : ℕ) ≠ p^k := by
  intro he
  rcases hu with rfl|rfl|rfl
  · exact hk.not_gt (h.power_edge_large hp he)
  · have h' : IsEulerBrick u a c := by
      simpa only [IsEulerBrick, add_comm, and_assoc, and_left_comm, and_comm] using h
    exact hk.not_gt (h'.power_edge_large hp he)
  · have h' : IsEulerBrick u b a := by
      simpa only [IsEulerBrick, add_comm, and_assoc, and_left_comm, and_comm] using h
    exact hk.not_gt (h'.power_edge_large hp he)

#print axioms IsEulerBrick.power_edge_large
#print axioms IsEulerBrick.no_small_power

end EulerBrick
