module

public import RandomSelection

@[expose] public section

/-!
Packing the failure charges. At most 1 + choose(d,2) distinct triangle
counts can occur at degree at most d. Charge the slots for smaller degrees first,
then bound the remaining tail by a closed, telescoping polynomial.
-/

noncomputable section

namespace TriangleSpectrum
open Finset SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

lemma triangle_degree (v : α) : G.numTrianglesAtVertex v ≤ (G.degree v).choose 2 := by
  rw [← G.card_neighborFinset_eq_degree, ← card_powersetCard]
  unfold numTrianglesAtVertex
  apply card_le_card_of_injOn (fun U => U.erase v)
  · intro U hU
    obtain ⟨hU, hv⟩ := mem_filter.mp hU
    have hc := mem_cliqueFinset_iff.mp hU
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro w hw
      obtain ⟨hne,hw⟩ := mem_erase.mp hw
      exact (G.mem_neighborFinset v w).mpr (hc.isClique hv hw (Ne.symm hne))
    · rw [card_erase_of_mem hv, hc.card_eq]
  · intro A hA B hB he
    have h := congrArg (insert v) he
    simpa [insert_erase (mem_filter.mp hA).2, insert_erase (mem_filter.mp hB).2] using h

lemma degree_slots (S : Finset α) (d : ℕ)
    (hinj : Set.InjOn G.numTrianglesAtVertex (S : Set α))
    (hdeg : ∀ v ∈ S, G.degree v ≤ d) :
    S.card ≤ d.choose 2 + 1 := by
  rw [← card_range (d.choose 2 + 1)]
  apply card_le_card_of_injOn G.numTrianglesAtVertex _ hinj
  intro v hv
  exact mem_range.mpr (Nat.lt_succ_of_le
    ((triangle_degree G v).trans (Nat.choose_le_choose 2 (hdeg v hv))))

variable (c : Bias)

def reserve (d : ℕ) : ℝ :=
  c.p ^ d * ((d : ℝ)^2 + (3*c.v-4)*(d + c.v - 1))

def allowance : ℝ := c.p * (3*c.v^2 - 4*c.v + 2)

lemma reserve_step (d : ℕ) :
    reserve c (d+1) = d * penalty c (d+1) + reserve c (d+2) := by
  unfold reserve penalty
  rw [pow_succ _ (d+1)]
  push_cast
  have h := congrArg (fun u : ℝ => c.p^(d+1) * (3*(d:ℝ)+3*c.v-1) * u) c.hpv
  linarith

lemma reserve_nonnegative (d : ℕ) : 0 ≤ reserve c d := by
  unfold reserve
  have hv := c.hv
  exact mul_nonneg (pow_nonneg c.hp _)
    (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) d])))

lemma penalty_nonnegative (d : ℕ) : 0 ≤ penalty c d := by
  unfold penalty
  exact mul_nonneg (pow_nonneg c.hp _)
    (add_nonneg c.hp (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr c.hq)))

lemma penalty_decreases (d : ℕ) : penalty c (d+1) ≤ penalty c d := by
  have hp : 0 ≤ c.p^d * (d : ℝ) * (1-c.p)^2 :=
    mul_nonneg (mul_nonneg (pow_nonneg c.hp _) (Nat.cast_nonneg _)) (sq_nonneg _)
  unfold penalty
  rw [pow_succ]
  push_cast
  linarith

lemma packed (d : ℕ) (S : Finset α)
    (hinj : Set.InjOn G.numTrianglesAtVertex (S : Set α))
    (hdeg : ∀ v ∈ S, G.degree v ≤ d) :
    (∑ v ∈ S, penalty c (G.degree v)) +
       ((d.choose 2 : ℝ) + 1 - S.card) * penalty c d + reserve c (d+1) ≤ allowance c := by
  induction d generalizing S with
  | zero =>
    have hs : (∑ v ∈ S, penalty c (G.degree v)) = S.card * penalty c 0 := by
      rw [sum_eq_card_nsmul (fun v hv => congrArg (penalty c) (Nat.eq_zero_of_le_zero (hdeg v hv))),
        nsmul_eq_mul]
    rw [hs]
    simp [reserve, penalty, allowance, Nat.choose]
    ring_nf
    exact le_rfl
  | succ d ih =>
    let P := S.filter (fun v => G.degree v ≤ d)
    have hP : P ⊆ S := filter_subset _ _
    have hd : ∀ v ∈ P, G.degree v ≤ d := fun _ h => (mem_filter.mp h).2
    have hi := hinj.mono (show (P : Set α) ⊆ (S : Set α) from hP)
    have ihP := ih P hi hd
    have hrest (v : α) (hv : v ∈ S \ P) : penalty c (G.degree v) = penalty c (d+1) := by
      obtain ⟨hv, hn⟩ := mem_sdiff.mp hv
      have hnot : ¬G.degree v ≤ d := fun hh => hn (mem_filter.mpr ⟨hv,hh⟩)
      have hle := hdeg v hv
      exact congrArg (penalty c) (by omega)
    have hsum : (∑ v ∈ S, penalty c (G.degree v)) =
        ((S.card : ℝ) - P.card) * penalty c (d+1) +
          (∑ v ∈ P, penalty c (G.degree v)) := by
      rw [← sum_sdiff hP, sum_eq_card_nsmul hrest, nsmul_eq_mul, card_sdiff_of_subset hP,
        Nat.cast_sub (card_le_card hP)]
    have hcap : (P.card : ℝ) ≤ (d.choose 2 : ℝ) + 1 := by
      exact_mod_cast degree_slots G P d hi hd
    have hr := mul_le_mul_of_nonneg_left (penalty_decreases c d)
      (sub_nonneg.mpr hcap)
    have hchoose : d.succ.choose 2 = d + d.choose 2 := by
      rw [Nat.choose_succ_succ d 1, Nat.choose_one_right]
    rw [hsum, hchoose, Nat.cast_add]
    rw [reserve_step c d] at ihP
    linarith

theorem bounded_penalty (S : Finset α)
    (hinj : Set.InjOn G.numTrianglesAtVertex (S : Set α)) :
    (∑ v ∈ S, penalty c (G.degree v)) ≤ allowance c := by
  let d := S.sup (fun v => G.degree v)
  have hdeg : ∀ v ∈ S, G.degree v ≤ d := fun _ hv => le_sup (f := fun v => G.degree v) hv
  have hcap : (S.card : ℝ) ≤ (d.choose 2 : ℝ) + 1 := by
    exact_mod_cast degree_slots G S d hinj hdeg
  have hr := mul_nonneg (sub_nonneg.mpr hcap) (penalty_nonnegative c d)
  linarith [packed G c d S hinj hdeg, reserve_nonnegative c (d+1)]

omit [Fintype α] in
/-- Pick exactly one representative of each value in a finite image. -/
lemma representatives (f : α → ℕ) (A : Finset α) :
    ∃ S : Finset α, Set.InjOn f (S : Set α) ∧ S.image f = A.image f := by
  induction A using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp⟩
  | @insert x A _ ih =>
    obtain ⟨S, hi, he⟩ := ih
    by_cases hx : f x ∈ S.image f
    · exact ⟨S, hi, by rw [image_insert, ← he, insert_eq_of_mem hx]⟩
    · refine ⟨insert x S, ?_, by rw [image_insert, image_insert, he]⟩
      intro u hu v hv huv
      rcases mem_insert.mp hu with rfl | huS <;> rcases mem_insert.mp hv with rfl | hvS
      · rfl
      · exact (hx (mem_image.mpr ⟨v, hvS, huv.symm⟩)).elim
      · exact (hx (mem_image.mpr ⟨u, huS, huv⟩)).elim
      · exact hi huS hvS huv

/-- One-parameter estimate for the triangle spectrum. -/
theorem adaptive_spectrum :
    (univ.image G.numTrianglesAtVertex).card * c.p - allowance c ≤
      (Fintype.card α : ℝ) - G.kDominationNumber 2 := by
  obtain ⟨S,hi,he⟩ := representatives G.numTrianglesAtVertex univ
  rw [← he, card_image_of_injOn hi]
  linarith [alteration c G S, bounded_penalty G c S hi]

theorem spectrum_bound :
    8 * G.kDominationNumber 2 + 5 * (univ.image G.numTrianglesAtVertex).card ≤
      8 * Fintype.card α + 63 := by
  let b : Bias := ⟨5/8, 8/3, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have ha := adaptive_spectrum G b
  dsimp [allowance,b] at ha
  have h : (24 : ℝ) * G.kDominationNumber 2 + 15 * (univ.image G.numTrianglesAtVertex).card ≤
      24 * Fintype.card α + 190 := by linarith
  have hh : 24 * G.kDominationNumber 2 + 15 * (univ.image G.numTrianglesAtVertex).card ≤
      24 * Fintype.card α + 190 := by exact_mod_cast h
  omega

/-- R times the defect is bounded by t + 3R³, for every integer R≥2. -/
theorem parametric_defect (r : ℕ) (hr : 2 ≤ r) :
    r * (G.kDominationNumber 2 + (univ.image G.numTrianglesAtVertex).card) ≤
      r * Fintype.card α + (univ.image G.numTrianglesAtVertex).card + 3 * r^3 := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hpos : 0 < (r : ℝ) := by linarith
  let b : Bias := ⟨((r:ℝ)-1) / r, r,
    div_nonneg (by linarith) hpos.le, (div_le_one hpos).mpr (by linarith), hr',
    div_mul_cancel₀ _ hpos.ne'⟩
  have ha := mul_le_mul_of_nonneg_right (adaptive_spectrum G b) hpos.le
  have hscale := b.hpv
  change b.p * (r : ℝ) = (r : ℝ) - 1 at hscale
  have hmul := congrArg (fun x : ℝ =>
    ((univ.image G.numTrianglesAtVertex).card - (3*(r:ℝ)^2-4*r+2))*x) hscale
  change (((univ.image G.numTrianglesAtVertex).card : ℝ)*b.p -
    b.p*(3*(r:ℝ)^2-4*r+2))*r ≤ _ at ha
  have hh : (r : ℝ) * (G.kDominationNumber 2 + (univ.image G.numTrianglesAtVertex).card) ≤
      (r : ℝ) * Fintype.card α + (univ.image G.numTrianglesAtVertex).card + 3 * (r:ℝ)^3 := by
    nlinarith [sq_nonneg ((r:ℝ)-1)]
  exact_mod_cast hh

theorem cubic_scale (r : ℕ) (hr : 2 ≤ r)
    (ht : (univ.image G.numTrianglesAtVertex).card ≤ r^3) :
    G.kDominationNumber 2 + (univ.image G.numTrianglesAtVertex).card ≤
      Fintype.card α + 4*r^2 := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < r by omega)
  have h := parametric_defect G r hr
  nlinarith

lemma spectrum_floor {n k t : ℕ} (h : 2 * k + t ≤ 2 * n) :
    (k : ℤ) ≤ ⌊(n : ℝ) - t / 2⌋ := by
  apply Int.le_floor.mpr
  have h' : (2 : ℝ) * k + t ≤ 2 * n := by exact_mod_cast h
  push_cast
  linarith

theorem large_spectrum
    (h : 60 ≤ (univ.image G.numTrianglesAtVertex).card ∨
      (56 ≤ (univ.image G.numTrianglesAtVertex).card ∧
        2 ∣ (univ.image G.numTrianglesAtVertex).card)) :
    (G.kDominationNumber 2 : ℤ) ≤
      ⌊(Fintype.card α : ℝ) - (univ.image G.numTrianglesAtVertex).card / 2⌋ := by
  apply spectrum_floor
  have h₁ := spectrum_bound G
  omega

end TriangleSpectrum
