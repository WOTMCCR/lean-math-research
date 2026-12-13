module
public import BinaryPatterns

@[expose] public section

namespace Equality
open Finset

variable {n i : ℕ} {d : ℕ → ℕ}

/-- One covering obligation in the step-two cycle. -/
def Hit (n : ℕ) (d : ℕ → ℕ) (i : ℕ) : Prop := 1 ≤ d (left n i) + d (right n i)

lemma sum_left (n : ℕ) (d : ℕ → ℕ) :
    ∑ i ∈ range n, d (left n i) = ∑ i ∈ range n, d i := by
  refine sum_bij' (fun i _ => left n i) (fun j _ => right n j) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · exact fun _ hi => mem_range.mpr (left_lt (mem_range.mp hi))
  · exact fun _ hi => mem_range.mpr (right_lt (mem_range.mp hi))
  · exact fun _ hi => right_left (mem_range.mp hi)
  · exact fun _ hi => left_right (mem_range.mp hi)

lemma sum_right (n : ℕ) (d : ℕ → ℕ) :
    ∑ i ∈ range n, d (right n i) = ∑ i ∈ range n, d i := by
  refine sum_bij' (fun i _ => right n i) (fun j _ => left n j) ?_ ?_ ?_ ?_
    (fun _ _ => rfl)
  · exact fun _ hi => mem_range.mpr (right_lt (mem_range.mp hi))
  · exact fun _ hi => mem_range.mpr (left_lt (mem_range.mp hi))
  · exact fun _ hi => left_right (mem_range.mp hi)
  · exact fun _ hi => right_left (mem_range.mp hi)

lemma all_count (h : ∀ i < n, Hit n d i) : n ≤ 2*∑ i ∈ range n, d i := by
  have hs : ∑ _i ∈ range n, (1:ℕ) ≤
      ∑ i ∈ range n, (d (left n i) + d (right n i)) :=
    sum_le_sum (fun i hi => h i (mem_range.mp hi))
  rw [sum_add_distrib,sum_left,sum_right] at hs
  simpa [two_mul] using hs

def part (d : ℕ → ℕ) (p i : ℕ) : ℕ := if i%2 = p then d i else 0

lemma part_sum (n : ℕ) (d : ℕ → ℕ) :
    (∑ i ∈ range n, part d 0 i) + (∑ i ∈ range n, part d 1 i) = ∑ i ∈ range n, d i := by
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold part
  split_ifs <;> omega

lemma half_count {p : ℕ} (hn : n%4 = 2) (hp : p ≤ 1) :
    ∑ i ∈ range n, (if i%2 = p then 1 else 0 : ℕ) = 2*(n/4)+1 := by
  have hx : ∀ i, i%2 = i%4%2 := by intro i;omega
  conv_lhs =>
    rw [show n = 4*(n/4)+2 by omega]
    arg 2;ext i;rw [hx i]
  rw [sum_mod4 (fun i => if i%2 = p then 1 else 0)]
  rcases (show p = 0 ∨ p = 1 by omega) with rfl|rfl <;> simp <;> omega

lemma part_count {p : ℕ} (hn : n%4 = 2) (hp : p ≤ 1)
    (h : ∀ i < n, i%2 = p → Hit n d i) :
    n/4+1 ≤ ∑ i ∈ range n, part d (1-p) i := by
  have hsum : ∑ i ∈ range n, (if i%2 = p then 1 else 0 : ℕ) ≤
      ∑ i ∈ range n, (part d (1-p) (left n i) + part d (1-p) (right n i)) := by
    refine sum_le_sum ?_
    intro i hi
    have hi' := mem_range.mp hi
    split
    · next he =>
      have hl : left n i%2 = 1-p := by unfold left;split <;> omega
      have hr : right n i%2 = 1-p := by unfold right;split <;> omega
      simpa only [part,hl,hr,ite_true] using (show 1 ≤ d (left n i) + d (right n i)
        from h i hi' he)
    · exact Nat.zero_le _
  rw [half_count hn hp,sum_add_distrib,sum_left,sum_right] at hsum
  omega

lemma part_count_relaxed (hn : n%4 = 2)
    (h : ∀ i < n, i ≠ 0 → Hit n d i) :
    n/4 ≤ ∑ i ∈ range n, part d 1 i := by
  have hsum : ∑ i ∈ range n, (if i%2 = 0 then 1 else 0 : ℕ) ≤
      ∑ i ∈ range n, (part d 1 (left n i) + part d 1 (right n i) +
        (if i = 0 then 1 else 0)) := by
    refine sum_le_sum ?_
    intro i hi
    have hi' := mem_range.mp hi
    by_cases hz : i = 0
    · subst i;simp
    by_cases he : i%2 = 0
    · have hl : left n i%2 = 1 := by unfold left;split <;> omega
      have hr : right n i%2 = 1 := by unfold right;split <;> omega
      simpa [part,hl,hr,hz,he] using (show 1 ≤ d (left n i) + d (right n i)
        from h i hi' hz)
    · simp [he]
  rw [half_count hn (by decide : 0 ≤ 1),sum_add_distrib,sum_add_distrib,sum_left,sum_right] at hsum
  have hz : (∑ i ∈ range n, if i = 0 then 1 else 0) = 1 := by simp [show 0 < n by omega]
  omega

lemma full_count (hn : n%4 = 2) (h : ∀ i < n, Hit n d i) :
    2*(n/4)+2 ≤ ∑ i ∈ range n, d i := by
  have h₀ : n/4+1 ≤ ∑ i ∈ range n, part d 0 i :=
    part_count hn (Nat.le_refl 1) (fun i hi _ => h i hi)
  have h₁ : n/4+1 ≤ ∑ i ∈ range n, part d 1 i :=
    part_count hn (show 0 ≤ 1 by decide) (fun i hi _ => h i hi)
  have := part_sum n d
  omega

lemma relaxed_count (hn : n%4 = 2) (h : ∀ i < n, i ≠ 0 → Hit n d i) :
    2*(n/4)+1 ≤ ∑ i ∈ range n, d i := by
  have h₀ : n/4+1 ≤ ∑ i ∈ range n, part d 0 i :=
    part_count hn (Nat.le_refl 1) (fun i hi he => h i hi (by omega))
  have h₁ := part_count_relaxed hn h
  have := part_sum n d
  omega

end Equality
