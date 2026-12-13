import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Group.Even
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

namespace EulerBrick

def IsEulerBrick (a b c : ℕ+) : Prop :=
  IsSquare (a^2 + b^2) ∧ IsSquare (a^2 + c^2) ∧ IsSquare (b^2 + c^2)

def IsPerfectCuboid (a b c : ℕ+) : Prop :=
  IsEulerBrick a b c ∧ IsSquare (a^2 + b^2 + c^2)

def Question : Prop := ∃ a b c : ℕ+, IsPerfectCuboid a b c

theorem squareNat (a : ℕ+) : IsSquare a ↔ ∃ d : ℕ, ↑a = d^2 := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨d, by simp only [hd, PNat.mul_coe, sq]⟩
  · rintro ⟨d, hd⟩
    have hpos : 0 < d := by
      by_contra! h
      have h0 : d = 0 := by omega
      have ha := a.2
      simp [h0] at hd
    exact ⟨⟨d, hpos⟩, PNat.coe_inj.mp (by change (a : ℕ) = d * d; simpa only [sq] using hd)⟩

theorem question_iff : Question ↔
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
      (∃ d : ℕ, a^2 + b^2 = d^2) ∧
      (∃ e : ℕ, a^2 + c^2 = e^2) ∧
      (∃ f : ℕ, b^2 + c^2 = f^2) ∧
      (∃ g : ℕ, a^2 + b^2 + c^2 = g^2) := by
  simp only [Question, IsPerfectCuboid, IsEulerBrick, squareNat, PNat.add_coe, PNat.pow_coe]
  constructor
  · rintro ⟨a, b, c, ⟨ab, ac, bc⟩, abc⟩
    exact ⟨a, b, c, a.2, b.2, c.2, ab, ac, bc, abc⟩
  · rintro ⟨a, b, c, ha, hb, hc, ab, ac, bc, abc⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨ab, ac, bc⟩, abc⟩

theorem euler_example : IsEulerBrick 44 117 240 := by
  simp only [IsEulerBrick, squareNat, PNat.add_coe, PNat.pow_coe, PNat.val_ofNat]
  exact ⟨⟨125, by decide⟩, ⟨244, by decide⟩, ⟨267, by decide⟩⟩

theorem not_perfect_example : ¬ IsPerfectCuboid 44 117 240 := by
  intro h
  have hg := h.2
  simp only [squareNat, PNat.add_coe, PNat.pow_coe, PNat.val_ofNat] at hg
  obtain ⟨d, hd⟩ := hg
  rcases le_or_gt d 270 with hh | hh
  · have hle := Nat.pow_le_pow_left hh 2
    norm_num at hd hle
    omega
  · have hge := Nat.pow_le_pow_left (show 271 ≤ d by omega) 2
    norm_num at hd hge
    omega

end EulerBrick

#print axioms EulerBrick.question_iff
#print axioms EulerBrick.euler_example
#print axioms EulerBrick.not_perfect_example
