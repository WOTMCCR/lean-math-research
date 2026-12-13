import PrimeTerminal

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PrimeBrick

variable {P Q F Y Z : ℤ} {p e : ℕ}
def Aligned (P z : ℤ) : Prop := ∃ a : ℤ, z = (P-1)*(2*a+1)

theorem Aligned.neg (h : Aligned P Z) : Aligned P (-Z) := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨-a-1, by ring⟩

theorem back_step (h1 : Aligned P ((2*P+1)*Y - 2*P*Z))
    (h2 : Aligned P ((2*P+1)*Z - 2*(P+1)*Y)) : Aligned P Y ∧ Aligned P Z := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  constructor
  · refine ⟨(2*P+1)*a + 2*P*b + 2*P, ?_⟩
    linear_combination (2*P+1)*ha + 2*P*hb
  · refine ⟨2*(P+1)*a + (2*P+1)*b + 2*P+1, ?_⟩
    linear_combination 2*(P+1)*ha + (2*P+1)*hb

theorem shrinking (hP : 4 ≤ P) (hy : P-1 < Y) (hz : 0 ≤ Z)
    (hn : (P+1)*Y^2 - P*Z^2 = (P-1)^2) :
    0 < (2*P+1)*Y - 2*P*Z ∧ (2*P+1)*Y - 2*P*Z < Y := by
  have hp : 0 < P := by omega
  have hpos : 0 < Y := by omega
  have hzgt : Y < Z := by
    by_contra! hle
    have h := mul_nonneg (sub_nonneg.mpr hle) (by omega : 0 ≤ Y+Z)
    have hs := mul_pos (sub_pos.mpr hy) (by omega : 0 < Y+(P-1))
    nlinarith only [hn, mul_nonneg hp.le h, hs]
  constructor
  · have hs : ((2*P+1)*Y)^2 - (2*P*Z)^2 = Y^2 + 4*P*(P-1)^2 := by
      linear_combination 4*P*hn
    have ht : 0 < Y^2 + 4*P*(P-1)^2 := by positivity
    by_contra! hle
    have : 0 ≤ (2*P+1)*Y + 2*P*Z := by positivity
    nlinarith only [hs, ht, mul_nonpos_of_nonpos_of_nonneg hle this]
  · nlinarith only [mul_lt_mul_of_pos_left hzgt hp]

def Mark (P z : ℤ) : Prop :=
  4*(P+1)*(P-1) ∣ z-(P-1) ∨ 4*(P+1)*(P-1) ∣ z+(P-1)

theorem Mark.neg (h : Mark P Z) : Mark P (-Z) := by
  rcases h with ⟨t, ht⟩|⟨t, ht⟩
  · exact Or.inr ⟨-t, by linear_combination -ht⟩
  · exact Or.inl ⟨-t, by linear_combination -ht⟩

theorem next_mark (hY : Aligned P Y) (hZ : Aligned P Z)
    (h : Mark P ((2*P+1)*Z - 2*(P+1)*Y)) : Mark P Z := by
  obtain ⟨a, ha⟩ := hY
  obtain ⟨b, hb⟩ := hZ
  rcases h with ⟨t, ht⟩|⟨t, ht⟩
  · exact Or.inr ⟨b-a-t, by linear_combination 2*(P+1)*hb - 2*(P+1)*ha - ht⟩
  · exact Or.inl ⟨b-a-t, by linear_combination 2*(P+1)*hb - 2*(P+1)*ha - ht⟩

theorem descend {Y Z : ℤ} (hp : p.Prime) (he : P = (p : ℤ)^e)
    (hP : P = 4 ∨ P = 9 ∨ 16 ≤ P) (hy : 0 < Y)
    (hn : (P+1)*Y^2 - P*Z^2 = (P-1)^2) : Aligned P Y ∧ Aligned P Z ∧ Mark P Z := by
  by_cases hsmall : Y ≤ P-1
  · have h := terminal hp he hP hy hsmall hn
    have hz : Z^2 = (P-1)^2 := by
      rw [h] at hn
      apply mul_left_cancel₀ (by omega : P ≠ 0)
      linear_combination -hn
    have c : Aligned P (P-1) := ⟨0, by ring⟩
    have cc : Mark P (P-1) := Or.inl ⟨0, by ring⟩
    refine ⟨h.symm ▸ c, ?_⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz with hz|hz
    · rw [hz]; exact ⟨c, cc⟩
    · rw [hz]; exact ⟨c.neg, cc.neg⟩
  let z : ℤ := if 0 ≤ Z then Z else -Z
  have hz : 0 ≤ z := by unfold z; split <;> omega
  have hs : z^2 = Z^2 := by unfold z; split <;> ring
  have eqn : (P+1)*Y^2 - P*z^2 = (P-1)^2 := by rwa [hs]
  obtain ⟨hlo, hlt⟩ := shrinking (by omega : 4 ≤ P) (by omega) hz eqn
  have hnew : (P+1)*((2*P+1)*Y-2*P*z)^2 - P*((2*P+1)*z-2*(P+1)*Y)^2 = (P-1)^2 := by
    linear_combination eqn
  obtain ⟨h1,h2,h3⟩ := descend hp he hP hlo hnew
  obtain ⟨hY,hZ⟩ := back_step h1 h2
  refine ⟨hY, ?_⟩
  have hz' := next_mark hY hZ h3
  unfold z at hZ hz'
  by_cases h0 : 0 ≤ Z
  · rw [ite_eq_left h0] at hZ hz'
    exact ⟨hZ, hz'⟩
  · rw [ite_eq_right h0] at hZ hz'
    exact ⟨by simpa only [neg_neg] using hZ.neg, by simpa only [neg_neg] using hz'.neg⟩
termination_by Y.toNat
decreasing_by exact (Int.toNat_lt_toNat hy).mpr hlt

theorem solve_pell (hp : p.Prime) (he : P = (p : ℤ)^e)
    (hP : P = 4 ∨ P = 9 ∨ 16 ≤ P)
    (hn : (P+1)*Y^2 - P*Z^2 = (P-1)^2) : Aligned P Y ∧ Aligned P Z ∧ Mark P Z := by
  have h0 : Y ≠ 0 := by
    rintro rfl
    nlinarith only [hn, mul_nonneg (show 0 ≤ P by omega) (sq_nonneg Z),
      sq_pos_of_pos (show 0 < P-1 by omega)]
  rcases lt_or_gt_of_ne h0 with hl|hl
  · have hh := descend hp he hP (neg_pos.mpr hl)
      (Z := Z) (by simpa only [neg_sq] using hn)
    exact ⟨by simpa only [neg_neg] using hh.1.neg, hh.2⟩
  · exact descend hp he hP hl hn

#print axioms solve_pell

end PrimeBrick
