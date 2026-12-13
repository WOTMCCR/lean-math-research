module
public import XBill
public import GapTools

@[expose] public section
namespace CGap
open Finset SimpleGraph


variable {n d : ℕ} {c : ℕ → Ink}

lemma total_pay (hd : 2 ≤ d) (c : ℕ → Ink) (n : ℕ) :
    Fee d (scan c n).1 + (∑ i ∈ range (n+1), credit d (c i)) ≤ d*(scan c n).2 := by
  induction n with
  | zero =>
    simpa [scan] using begin_pay hd (c 0)
  | succ n ih =>
    have h := paint_pay hd (scan c n).1 (c (n+1))
    simp only [scan,Nat.mul_add]
    rw [sum_range_succ]
    omega

lemma pure_scan_le (c : ℕ → Ink) (n : ℕ) :
    (scan c n).1.info.2 < 3 →
      (scan c n).1.info.2 = (n+1)%3 ∧ (∀ i ≤ n, c i = .one) := by
  induction n with
  | zero =>
    have he := (init_pay (c 0)).2.2.2.2
    simp only [scan,he]
    split
    · next h => simp [h]
    · omega
  | succ n ih =>
    have he := (credited (scan c n).1 (c (n+1))).2.2.2.2
    simp only [scan,he,followPure]
    split
    · next h =>
      obtain ⟨hx,hh⟩ := ih h.1
      intro _
      refine ⟨by omega,?_⟩
      intro i hi
      rcases (show i ≤ n ∨ i = n+1 by omega) with hl|rfl
      exact hh i hl
      exact h.2
    · omega

lemma leaf_paid (hd : 2 ≤ d) (t : ℕ) (a b : Ink) :
    charge d 1 a + charge d (t+1) b ≤
      1 + d*leafTick a + charge d t (applySig (leafSig a) b) := by
  cases a <;> cases b <;> simp [charge,applySig,leafSig,leafTick] <;> omega

lemma parent_paid (hd : 2 ≤ d) (t : ℕ) (s : Sig) (a : Ink) :
    charge d (t+2) a ≤ due s d + charge d t (applySig s a) := by
  cases s <;> cases a <;> simp [charge,applySig,due] <;> omega

lemma paid_word (hd : 2 ≤ d) (c : ℕ → Ink) (n t : ℕ) (a : Ink) :
    (∑ i ∈ range (n+1), charge d 2 (c i)) + charge d (t+2) a ≤
      n+2 + d*(scan c n).2 + hot d (scan c n).1 +
        charge d t (applySig (scan c n).1.info.1 a) := by
  have hp := parent_paid hd t (scan c n).1.info.1 a
  have hq := total_pay hd c n
  have hf := finish_pay hd (scan c n).1
  have hw : ∀ i, charge d 2 (c i) = credit d (c i)+1 := by
    intro i
    unfold credit
    cases c i <;> simp [charge] <;> omega
  simp_rw [hw]
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul,mul_one]
  omega

end CGap
