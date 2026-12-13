module
public import WestSwitch

@[expose] public section
namespace West
open Finset
set_option linter.unusedSectionVars false
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "V" => I × J
local notation "Perm" => Equiv.Perm V


noncomputable def aligned (x y : V) : Finset Perm :=
  (perms V).filter (fun p => (p x).1 = (p y).1)

theorem aligned_eq {x y z : V} (hy : y ≠ x) (hz : z ≠ x) :
    (aligned x y).card = (aligned x z).card := by
  apply card_nbij' (fun p => swap p y z) (fun p => swap p y z)
  · intro p hp
    have h := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_perms _, by
      simpa only [swap,Equiv.trans_apply,Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hy.symm hz.symm] using h⟩
  · intro p hp
    have h := (mem_filter.mp hp).2
    exact mem_filter.mpr ⟨mem_perms _, by
      simpa only [swap,Equiv.trans_apply,Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hy.symm hz.symm] using h⟩
  · intro p _; exact swap_twice _ _ _
  · intro p _; exact swap_twice _ _ _

theorem aligned_le {x y : V} (hy : y ≠ x) :
    Fintype.card V * (aligned x y).card ≤ (perms V).card * Fintype.card J := by
  calc
    _ = ∑ _z : V, (aligned x y).card := by simp
    _ ≤ ∑ z : V, (aligned x z).card := by
      apply sum_le_sum
      intro z _
      by_cases hz : z = x
      · subst z; simp [aligned]; exact card_filter_le _ _
      · exact (aligned_eq hy hz).le
    _ = ∑ p ∈ perms V, (univ.filter (fun z => (p x).1 = (p z).1)).card := by
      exact trans_count univ (perms V) (fun z p => (p x).1 = (p z).1)
    _ = _ := by
      apply sum_const_nat
      intro p _
      simpa only [row,eq_comm] using row_card p (p x).1

theorem first_moment (P : Finset Perm) (hn : 0 < Fintype.card V) :
    (∑ p ∈ perms V, (bad P p).card) ≤
      (Fintype.card J * (P.card * Fintype.card J)) * (perms V).card := by
  apply Nat.le_of_mul_le_mul_left _ hn
  unfold bad
  rw [trans_count (perms V) (pairs P) (fun p t => (p t.1).1 = (p t.2).1), mul_sum]
  calc
    _ ≤ ∑ _ ∈ pairs P, (perms V).card * Fintype.card J := by
      apply sum_le_sum
      rintro ⟨x,y⟩ h
      exact aligned_le (mem_neighbors.mp (mem_pairs.mp h)).1
    _ = (pairs P).card * ((perms V).card * Fintype.card J) := by simp
    _ ≤ _ := by
      apply le_trans (Nat.mul_le_mul_right _ (pairs_bound P))
      exact le_of_eq (by ring)

theorem half_good {α : Type} (s : Finset α) (f : α → ℕ) {K : ℕ} (hK : 0 < K)
    (h : 2 * ∑ x ∈ s, f x ≤ K * s.card) :
    s.card ≤ 2 * (s.filter (fun x => f x ≤ K)).card := by
  let t := s.filter fun x => ¬ f x ≤ K
  have h₁ : K * t.card ≤ ∑ x ∈ s, f x := by
    calc
      _ = ∑ _ ∈ t, K := by simp [mul_comm]
      _ ≤ ∑ x ∈ t, f x := sum_le_sum fun x hx => le_of_not_ge (mem_filter.mp hx).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have h₂ : 2 * t.card ≤ s.card := by
    apply Nat.le_of_mul_le_mul_left _ hK
    rw [mul_left_comm]
    exact le_trans (Nat.mul_le_mul_left _ h₁) h
  have h₃ : (s.filter (fun x => f x ≤ K)).card + t.card = s.card :=
    card_filter_add_card_filter_not _
  omega

def loss (n K : ℕ) := 2 * (1+n*n)^K

theorem legal_fraction (P : Finset Perm) {K : ℕ} (hk₀ : 0 < K)
    (hk : 2 * Fintype.card J * (P.card * Fintype.card J) ≤ K)
    (hn : K < Fintype.card V) :
    (perms V).card ≤ loss (Fintype.card V) K * (near P 0).card := by
  have h : (perms V).card ≤ 2 * (near P K).card := by
    refine half_good _ (fun p => (bad P p).card) hk₀ ?_
    apply le_trans (Nat.mul_le_mul_left _ (first_moment P (by omega)))
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hk
  rw [loss, mul_assoc]
  exact h.trans (Nat.mul_le_mul_left _ (near_le _ _ (lt_of_le_of_lt hk hn)))

end West
