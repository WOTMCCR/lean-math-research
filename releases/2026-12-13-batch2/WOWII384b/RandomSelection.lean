module

public import TriangleDomain
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
A finite-product alteration bound for two-domination. A false coordinate marks
a tentative omission. A tentative omission is kept only when at least two
neighbors had true coordinates; this makes the omitted set feasible.
-/

noncomputable section
namespace TriangleSpectrum

open Finset SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- p is the deletion bias and v is the reciprocal of the retention probability. -/
structure Bias where
  p : ℝ
  v : ℝ
  hp : 0 ≤ p
  hq : p ≤ 1
  hv : 2 ≤ v
  hpv : p * v = v - 1

variable (c : Bias)

def weight (b : Bool) : ℝ := if b then (1 - c.p) else c.p

def mass (f : α → Bool) : ℝ := ∏ i, weight c (f i)

lemma weight_nonneg (b : Bool) : 0 ≤ weight c b := by
  cases b <;> simp [weight, c.hp, c.hq]

omit [DecidableEq α] in
lemma mass_nonneg (f : α → Bool) : 0 ≤ mass c f :=
  prod_nonneg fun i _ => weight_nonneg c (f i)

lemma mass_sum : ∑ f : α → Bool, mass c f = 1 := by
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : α) (b : Bool) => weight c b)]
  simp [weight]

/-- Mass of one assignment compatible with a pattern on S, zero otherwise. -/
def pattern (S : Finset α) (g f : α → Bool) : ℝ :=
  if ∀ i ∈ S, f i = g i then mass c f else 0

lemma pattern_nonneg (S : Finset α) (g f : α → Bool) : 0 ≤ pattern c S g f := by
  unfold pattern
  split <;> simp [mass_nonneg]

lemma pattern_sum (S : Finset α) (g : α → Bool) :
    ∑ f : α → Bool, pattern c S g f = ∏ i ∈ S, weight c (g i) := by
  let W : α → Bool → ℝ := fun i b =>
    if i ∉ S ∨ b = g i then weight c b else 0
  have hW (f : α → Bool) : pattern c S g f = ∏ i, W i (f i) := by
    unfold W
    rw [prod_ite_zero]
    have hiff : (∀ i ∈ S, f i = g i) ↔ (∀ i ∈ univ, i ∉ S ∨ f i = g i) := by
      simp [or_iff_not_imp_left]
    simp only [pattern, mass, hiff]
    split <;> simp_all only
  have hWsum (i : α) : ∑ b : Bool, W i b = if i ∈ S then weight c (g i) else 1 := by
    rw [Fintype.sum_bool]
    by_cases hi : i ∈ S <;> cases hgi : g i <;> norm_num [W, hi, hgi, weight]
  simp_rw [hW]
  rw [← Fintype.prod_sum W]
  simp_rw [hWsum]
  rw [← prod_filter]
  simp

def penalty (d : ℕ) : ℝ := c.p ^ d * (c.p + d * (1 - c.p))

def earned (N : Finset α) (v : α) (f : α → Bool) : ℝ :=
  if f v = false ∧ 2 ≤ (N.filter (fun j => f j = true)).card then mass c f else 0

omit [DecidableEq α] in
lemma earned_nonneg (N : Finset α) (v : α) (f : α → Bool) : 0 ≤ earned c N v f := by
  unfold earned
  split <;> simp [mass_nonneg]

lemma split_mass (N : Finset α) (v : α) (f : α → Bool) :
    pattern c {v} (fun _ => false) f ≤
    earned c N v f + pattern c (insert v N) (fun _ => false) f +
      ∑ u ∈ N, pattern c (insert v N) (fun j => decide (j = u)) f := by
  have h0 := pattern_nonneg c (insert v N) (fun _ => false) f
  have h1 : 0 ≤ ∑ u ∈ N, pattern c (insert v N) (fun j => decide (j = u)) f :=
    sum_nonneg fun u _ => pattern_nonneg c _ _ _
  have h2 := earned_nonneg c N v f
  by_cases hf : f v = false
  · have hm : pattern c {v} (fun _ => false) f = mass c f := by simp [pattern,hf]
    rw [hm]
    let P := N.filter fun j => f j = true
    by_cases hp : 2 ≤ P.card
    · have he : earned c N v f = mass c f := ite_eq_left ⟨hf, hp⟩
      rw [he]
      linarith
    have hpp : P.card ≤ 1 := by omega
    by_cases hne : P.Nonempty
    · obtain ⟨u,hu⟩ := hne
      have huN : u ∈ N := (mem_filter.mp hu).1
      have hsing : pattern c (insert v N) (fun j => decide (j = u)) f = mass c f := by
        apply ite_eq_left
        intro j hj
        by_cases hju : j = u
        · subst j
          simpa using (mem_filter.mp hu).2
        have hfalse : f j = false := by
          rcases mem_insert.mp hj with rfl | hj
          · exact hf
          cases hjf : f j with
          | false => rfl
          | true => exact (hju (card_le_one.mp hpp j (mem_filter.mpr ⟨hj, hjf⟩) u hu)).elim
        simp [hju, hfalse]
      have hle := single_le_sum (s := N)
        (f := fun u => pattern c (insert v N) (fun j => decide (j = u)) f)
        (fun i _ => pattern_nonneg c _ _ _) huN
      rw [hsing] at hle
      linarith
    · have hnone : pattern c (insert v N) (fun _ => false) f = mass c f := by
        apply ite_eq_left
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact hf
        cases hjf : f j with
        | false => rfl
        | true => exact (hne ⟨j, mem_filter.mpr ⟨hj, hjf⟩⟩).elim
      rw [hnone]
      linarith
  · have hm : pattern c {v} (fun _ => false) f = 0 := by simp [pattern, hf]
    rw [hm]
    linarith

lemma earned_sum (N : Finset α) (v : α) (hv : v ∉ N) :
    c.p - penalty c N.card ≤ ∑ f : α → Bool, earned c N v f := by
  have h := sum_le_sum (s := univ) (fun f _ => split_mass c N v f)
  rw [pattern_sum, sum_add_distrib, sum_add_distrib, pattern_sum,
    sum_comm (s := (univ : Finset (α → Bool))) (t := N)] at h
  have hpat (u : α) (hu : u ∈ N) :
      (∑ f : α → Bool, pattern c (insert v N) (fun j => decide (j = u)) f) =
        (1 - c.p) * c.p ^ N.card := by
    rw [pattern_sum, ← mul_prod_erase _ _ (mem_insert_of_mem hu)]
    have hu' := mem_insert_of_mem (b := v) hu
    have hprod : (∏ j ∈ (insert v N).erase u, weight c (decide (j = u))) =
        ∏ _j ∈ (insert v N).erase u, c.p := by
      apply prod_congr rfl
      intro j hj
      simp [weight,(mem_erase.mp hj).1]
    rw [hprod,prod_const,card_erase_of_mem hu',card_insert_of_notMem hv]
    simp [weight]
  have htotal := sum_congr (s₁ := N) rfl hpat
  rw [htotal, sum_const, nsmul_eq_mul, prod_singleton, prod_const,
    card_insert_of_notMem hv, pow_succ] at h
  norm_num only [weight, Bool.false_eq_true, ite_false] at h
  unfold penalty
  linarith

variable (G : SimpleGraph α) [DecidableRel G.Adj]

/-- A set whose complement is two-dominating certifies this lower bound on the saving. -/
theorem feasible_bound (U : Finset α)
    (hU : ∀ v ∈ U, 2 ≤ ((G.neighborFinset v).filter fun w => w ∉ U).card) :
    G.kDominationNumber 2 + U.card ≤ Fintype.card α := by
  have hd : G.IsKDominating 2 (univ \ U) := by
    intro v hv
    have hvU : v ∈ U := by simpa using hv
    apply (hU v hvU).trans
    apply card_le_card
    intro w hw
    rcases mem_filter.mp hw with ⟨hw, hu⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ w, hu⟩, (G.mem_neighborFinset v w).mp hw⟩
  have hle : G.kDominationNumber 2 ≤ (univ \ U).card := Nat.sInf_le ⟨_, hd, rfl⟩
  exact (Nat.add_le_add_right hle U.card).trans_eq
    ((card_sdiff_add_card_eq_card (subset_univ U)).trans card_univ)

lemma earned_upper (S : Finset α) (f : α → Bool) :
    ∑ v ∈ S, earned c (G.neighborFinset v) v f ≤
    ((Fintype.card α : ℝ) - G.kDominationNumber 2) * mass c f := by
  let P := fun v => f v = false ∧
    2 ≤ ((G.neighborFinset v).filter fun j => f j = true).card
  let U := S.filter P
  have hU : ∀ v ∈ U, 2 ≤ ((G.neighborFinset v).filter fun w => w ∉ U).card := by
    intro v hv
    obtain ⟨_, _, h₂⟩ := mem_filter.mp hv
    apply h₂.trans
    apply card_le_card
    intro w hw
    obtain ⟨hw, hf⟩ := mem_filter.mp hw
    apply mem_filter.mpr
    refine ⟨hw, ?_⟩
    intro hu
    have hwf := (mem_filter.mp hu).2.1
    simp [hf] at hwf
  have hcard : (G.kDominationNumber 2 : ℝ) + U.card ≤ Fintype.card α := by
    exact_mod_cast feasible_bound G U hU
  have hsum : ∑ v ∈ S, earned c (G.neighborFinset v) v f = (U.card : ℝ) * mass c f := by
    unfold earned
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [hsum]
  exact mul_le_mul_of_nonneg_right (by linarith) (mass_nonneg c f)

/-- Finite weighted selection. S is arbitrary; constraints use the full graph. -/
theorem alteration (S : Finset α) :
    S.card * c.p - (∑ v ∈ S, penalty c (G.degree v)) ≤
      (Fintype.card α : ℝ) - G.kDominationNumber 2 := by
  have h₁ (v : α) : c.p - penalty c (G.degree v) ≤
      ∑ f : α → Bool, earned c (G.neighborFinset v) v f := by
    simpa using earned_sum c (G.neighborFinset v) v (by simp)
  have h := sum_le_sum (s := S) fun v _ => h₁ v
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_comm] at h
  refine h.trans ?_
  have hu := sum_le_sum (s := univ) fun f _ => earned_upper c G S f
  rw [← mul_sum, mass_sum, mul_one] at hu
  exact hu

end TriangleSpectrum
