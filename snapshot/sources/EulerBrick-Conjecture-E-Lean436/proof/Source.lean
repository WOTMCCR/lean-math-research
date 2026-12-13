import BrickLeg

set_option autoImplicit false

namespace PerfectCuboid

structure IsEulerBrick (a b c : ℕ) : Prop where
  pos_a : 0 < a
  pos_b : 0 < b
  pos_c : 0 < c
  sq_ab : IsSquare (a ^ 2 + b ^ 2)
  sq_bc : IsSquare (b ^ 2 + c ^ 2)
  sq_ca : IsSquare (c ^ 2 + a ^ 2)

theorem square_coe (n : ℕ+) : IsSquare n ↔ IsSquare (n:ℕ) := by
  rw [EulerBrick.squareNat]
  simp only [IsSquare, sq]

theorem source_equiv (a b c : ℕ+) :
    IsEulerBrick a b c ↔ EulerBrick.IsEulerBrick a b c := by
  simp only [EulerBrick.IsEulerBrick, square_coe, PNat.add_coe, PNat.pow_coe]
  constructor
  · intro h
    exact ⟨h.sq_ab, by rw [add_comm]; exact h.sq_ca, h.sq_bc⟩
  · rintro ⟨hab,hac,hbc⟩
    exact ⟨a.2,b.2,c.2,hab,hbc,by rw [add_comm]; exact hac⟩

theorem exists_equation {p : ℕ} (hp : p.Prime)
    (h : ∃ k b c, IsEulerBrick (p ^ k) b c) :
    ∃ m s, 0 < m ∧ 0 < s ∧ BrickPrimePower.BrickEq p m s := by
  obtain ⟨k,b,c,h⟩ := h
  have hg := (source_equiv ⟨_,h.pos_a⟩ ⟨_,h.pos_b⟩ ⟨_,h.pos_c⟩).mp h
  obtain ⟨_,_,m,s,_,hm,hs,_,he⟩ := hg.power_edge_condition (k:=k) hp rfl
  exact ⟨m,s,hm,hs,he⟩

#print axioms source_equiv
#print axioms exists_equation

end PerfectCuboid
