module
public import WestClaim

@[expose] public section
namespace West

set_option exponentiation.threshold 2048 in
set_option maxHeartbeats 800000 in
theorem short_range (k L : ℕ) (h : 34 ≤ k) (h' : k < 52) : Claim k L := by
  rcases show k=34 ∨ k=35 ∨ k=36 ∨ k=37 ∨ k=38 ∨ k=39 ∨ k=40 ∨ k=41 ∨ k=42 ∨ k=43 ∨ k=44 ∨ k=45 ∨ k=46 ∨ k=47 ∨ k=48 ∨ k=49 ∨ k=50 ∨ k=51 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact from_certificate L 15 22 16 37 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold Certificate; decide +kernel)
  · exact from_certificate L 11 16 16 35 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold Certificate; decide +kernel)
  · exact from_certificate L 15 22 17 36 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold Certificate; decide +kernel)
  · exact from_certificate L 11 16 17 37 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold Certificate; decide +kernel)
  · exact from_certificate L 4 6 18 39 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold Certificate; decide +kernel)
  · exact from_certificate L 6 9 18 39 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold Certificate; decide +kernel)
  · exact from_certificate L 2 3 19 40 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold Certificate; decide +kernel)
  · exact from_certificate L 2 3 19 41 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold Certificate; decide +kernel)
  · exact from_certificate L 2 3 20 42 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold Certificate; decide +kernel)
  · exact from_certificate L 2 3 20 43 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold Certificate; decide +kernel)
  · exact from_certificate L 2 3 21 44 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold Certificate; decide +kernel)
  · exact from_certificate L 2 3 21 45 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold Certificate; decide +kernel)
  · exact from_certificate L 2 3 22 46 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold Certificate; decide +kernel)
  · exact from_certificate L 2 3 22 47 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold Certificate; decide +kernel)
  · exact from_certificate L 2 3 23 48 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold Certificate; decide +kernel)
  · exact from_certificate L 2 3 23 49 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold Certificate; decide +kernel)
  · exact from_certificate L 2 3 24 50 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold Certificate; decide +kernel)
  · exact from_certificate L 2 3 24 51 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by unfold Certificate; decide +kernel)

theorem all_uniformities (k L : ℕ) (hk : 33 ≤ k) : Claim k L := by
  by_cases h : k < 52
  · by_cases h' : k = 33
    · subst k;exact thirty_three L
    · exact short_range k L (by omega) h
  · exact from_certificate L 2 3 ((k+23)/3) k (by omega) (by omega)
      (by omega) (by omega) (by unfold reg;omega) (by omega) (large_certificate k (by omega))

end West
