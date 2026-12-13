module
public import SDomain

@[expose] public section
namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


def valid (f : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ i, f i ≤ 1) ∧ (∀ i, i+2 < n → f i + f (i+1) + f (i+2) ≤ 2)

def score (f : ℕ → ℕ) (s k : ℕ) := ∑ i ∈ range k, f (s+i)

variable {f : ℕ → ℕ} {n s k : ℕ}

lemma concat (f : ℕ → ℕ) (s k l : ℕ) :
    score f s (k+l) = score f s k + score f (s+k) l := by
  unfold score
  rw [sum_range_add]
  simp only [Nat.add_assoc]

lemma trio (f : ℕ → ℕ) (s : ℕ) :
    score f s 3 = f s + f (s+1) + f (s+2) := by
  simp [score,sum_range_succ]

lemma duo (f : ℕ → ℕ) (s : ℕ) :
    score f s 2 = f s + f (s+1) := by
  simp [score,sum_range_succ]

lemma cap (h : valid f n) (hs : s+3*k ≤ n) :
    score f s (3*k) ≤ 2*k := by
  induction k with
  | zero => simp [score]
  | succ k ih =>
    rw [Nat.mul_succ,concat,trio]
    have hu := h.2 (s+3*k) (by omega)
    have := ih (by omega)
    omega

lemma exact_trios
    (h : ∀ i, i < k → f (3*i)+f (3*i+1)+f (3*i+2) = 2) :
    score f 0 (3*k) = 2*k := by
  induction k with
  | zero => simp [score]
  | succ k ih =>
    rw [Nat.mul_succ,concat,trio, zero_add,h k (by omega),ih (fun i hi => h i (by omega))]
    omega

lemma path_split (h : valid f (6*k+2)) {i : ℕ} (hi : i ≤ 2*k) :
    score f 0 (6*k+2) ≤ 4*k + f (3*i) + f (3*i+1) := by
  have ht := cap (s := 0) (k := i) h (by omega)
  have hu := cap (s := 3*i+2) (k := 2*k-i) h (by omega)
  rw [show 6*k+2 = 3*i+(2+3*(2*k-i)) by omega,concat,zero_add,concat,duo]
  omega

lemma path_high (h : valid f (6*k+2)) : score f 0 (6*k+2) ≤ 4*k+2 := by
  have := path_split (i:=0) h (by omega)
  have u := h.1 0
  have v := h.1 1
  simp only [Nat.mul_zero,zero_add] at this
  omega

lemma path_port (h : valid f (6*k+2)) (he : score f 0 (6*k+2) = 4*k+2)
    {i : ℕ} (hi : i ≤ 2*k) : f (3*i) = 1 ∧ f (3*i+1) = 1 := by
  have := path_split h hi
  have u := h.1 (3*i)
  have v := h.1 (3*i+1)
  omega

lemma ring_high (h : valid f (6*k+4))
    (h₀ : f (6*k+3)+f 0+f 1 ≤ 2) (hl : f (6*k+2)+f (6*k+3)+f 0 ≤ 2) :
    score f 0 (6*k+4) ≤ 4*k+2 := by
  by_contra! he
  have hc := cap (s:=0) (k:=2*k+1) h (by omega)
  have hd := cap (s:=1) (k:=2*k+1) h (by omega)
  have ha : score f 0 (6*k+4) = score f 0 (3*(2*k+1)) + f (6*k+3) := by
    rw [show 6*k+4 = 3*(2*k+1)+1 by omega,concat]
    simp [score,show 3*(2*k+1) = 6*k+3 by omega]
  have hb : score f 0 (6*k+4) = f 0 + score f 1 (3*(2*k+1)) := by
    rw [show 6*k+4 = 1+3*(2*k+1) by omega,concat]
    simp [score]
  have hu := h.1 0
  have hv := h.1 (6*k+3)
  have hm := cap (s:=2) (k:=2*k) h (by omega)
  have ht : score f 0 (6*k+4) =
      f 0 + f 1 + (score f 2 (3*(2*k)) + (f (6*k+2) + f (6*k+3))) := by
    rw [show 6*k+4 = 2+(3*(2*k)+2) by omega,concat,zero_add,concat,duo,duo]
    rw [show 2+3*(2*k) = 6*k+2 by omega]
  omega

end SG
