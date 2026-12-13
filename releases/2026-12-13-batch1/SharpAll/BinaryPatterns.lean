module
public import Gluing

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {n i j : ℕ} {occ : ℕ → Prop}

lemma binary_pattern (n : ℕ) (occ : ℕ → Prop) (P : ℕ → Bool)
    (h : ∀ i < n, ¬occ i → P (left n i) ≠ P (right n i)) :
    Pattern n occ P (fun x => !(P x)) := by
  constructor
  · have he : ∀ b, wt b (!b) = 1 := by intro b;cases b <;> rfl
    simp [he]
  · intro i hi hn
    have ht := h i hi hn
    unfold Saw
    cases hp : P (left n i) <;> cases hq : P (right n i) <;> simp_all
  · intro i _ _
    unfold Saw
    cases P i <;> cases hq : P (left n i) <;> simp [hq]

def period (shift i : ℕ) : Bool := decide ((i+shift)%4 < 2)

lemma period_pattern (hn : 3 ≤ n) (h : n % 4 = 0 ∨ (n % 2 = 1 ∧ occ 0)) :
    ∃ P Q, Pattern n occ P Q := by
  let P := period (if n%4 = 3 then 1 else 0)
  refine ⟨P,_,binary_pattern _ _ _ ?_⟩
  intro i hi hno he
  have ht : n % 4 ≠ 0 → i ≠ 0 := fun hne e => hno (e.symm ▸ (h.resolve_left hne).2)
  have he' : P (left n i) = true ↔ P (right n i) = true := by rw [he]
  simp only [P,period,decide_eq_true_eq] at he'
  unfold left right at he'
  split_ifs at he' <;> omega

def stretch (j i : ℕ) : Bool := decide ((if i ≤ j then i else i-1)%4 < 2)

set_option maxHeartbeats 800000 in
lemma opposite_pattern (hn : n % 4 = 2) (h₀ : occ 0) (hj : j < n)
    (ho : j%2 = 1) (hl : occ j) : ∃ P Q, Pattern n occ P Q := by
  refine ⟨stretch j,_,binary_pattern _ _ _ ?_⟩
  intro i hi hno he
  have hne : i ≠ 0 := fun e => hno (e.symm ▸ h₀)
  have hne' : i ≠ j := fun e => hno (e.symm ▸ hl)
  have he' : stretch j (left n i) = true ↔ stretch j (right n i) = true := by rw [he]
  simp only [stretch,decide_eq_true_eq] at he'
  unfold left right at he'
  split_ifs at he' <;> omega

lemma sum_turn (hj : j < n) (f : ℕ → ℕ) :
    ∑ i ∈ range n, f (turn n j i) = ∑ i ∈ range n, f i := by
  refine sum_bij (fun i _ => turn n j i) (fun _ hi =>
    mem_range.mpr (turn_lt hj (mem_range.mp hi))) ?_ ?_ (fun _ _ => rfl)
  · exact fun _ ha _ hb he => turn_inj hj (mem_range.mp ha) (mem_range.mp hb) he
  · intro i hi
    obtain ⟨k,hk,he⟩ := turn_onto hj (mem_range.mp hi)
    exact ⟨k,mem_range.mpr hk,he⟩

lemma sum_mod4 (f : ℕ → ℕ) (k : ℕ) :
    (∑ i ∈ range (4*k+2), f (i%4)) =
      k*(f 0+f 1+f 2+f 3) + f 0+f 1 := by
  induction k with
  | zero => simp [sum_range_succ]
  | succ k ih =>
    rw [show 4*(k+1)+2 = 4*k+2+1+1+1+1 by omega,
      sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,ih]
    rw [show (4*k+2)%4 = 2 by omega,show (4*k+2+1)%4 = 3 by omega,
      show (4*k+2+1+1)%4 = 0 by omega,show (4*k+2+1+1+1)%4 = 1 by omega,
      Nat.succ_mul]
    omega

end Equality
