import Shape

set_option autoImplicit false

namespace EulerBrick

variable {a b c : ℕ+} {p k : ℕ}

theorem IsEulerBrick.power_edge_fourth (h : IsEulerBrick a b c)
    (hp : p.Prime) (he : (a : ℕ) = p^k) : 40000000000000000000 < k := by
  obtain ⟨_, _, m, s, hk, hm, hs, _, hq⟩ := h.power_edge_condition hp he
  have h1 := hq.quintillion hp hm hs
  omega

theorem IsEulerBrick.no_small_power_fourth (h : IsEulerBrick a b c)
    (u : ℕ+) (hu : u=a ∨ u=b ∨ u=c) (hp : p.Prime)
    (hk : k ≤ 40000000000000000000) : (u : ℕ) ≠ p^k := by
  intro he
  rcases hu with rfl|rfl|rfl
  · exact hk.not_gt (h.power_edge_fourth hp he)
  · have h' : IsEulerBrick u a c := by
      simpa only [IsEulerBrick, add_comm, and_assoc, and_left_comm, and_comm] using h
    exact hk.not_gt (h'.power_edge_fourth hp he)
  · have h' : IsEulerBrick u b a := by
      simpa only [IsEulerBrick, add_comm, and_assoc, and_left_comm, and_comm] using h
    exact hk.not_gt (h'.power_edge_fourth hp he)

#print axioms IsEulerBrick.no_small_power_fourth

end EulerBrick
