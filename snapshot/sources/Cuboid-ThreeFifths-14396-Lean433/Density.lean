import Separation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

/-! An explicit count for a computable set containing the exceptional
co-factors. No assumption about existence is made. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4500000
namespace PowerBound
namespace Rare
open Finset
variable {j d x m n X L : ℕ}

theorem power_step (x y k : ℕ) :
    x^(k+1)+(k+1)*y*x^k ≤ (x+y)^(k+1) ∧
    (x+y)^(k+1) ≤ x^(k+1)+(k+1)*y*(x+y)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have lo := Nat.pow_le_pow_left (show x ≤ x+y by omega) (k+1)
    have h := Nat.mul_le_mul_left y lo
    obtain ⟨il,iu⟩ := ih
    constructor
    · simp only [pow_succ] at h il ⊢
      nlinarith only [h,Nat.mul_le_mul_left x il]
    simp only [pow_succ] at iu ⊢
    nlinarith only [Nat.mul_le_mul_left x iu,
      Nat.zero_le ((k+1)*y^2*(x+y)^k)]

theorem differential (hj : 32≤j) : (j+1)^27 ≤ j^27+81*j^26 := by
  have e : 32*(j+1) ≤ 33*j := by nlinarith only [hj]
  have h0 := Nat.pow_le_pow_left e 26
  rw [mul_pow,mul_pow] at h0
  have he : (j+1)^26 ≤ 3*j^26 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<(32:ℕ)^26 by decide)
    exact h0.trans (by
      rw [←mul_assoc]
      exact Nat.mul_le_mul_right _ (by decide))
  have a := (power_step j 1 26).2
  norm_num at a
  linarith only [he,a]

theorem step (hj : j^27 ≤ 2^121*m^26)
    (hp : 0<m) (hd : 0<d) (hmd : m < 2^67*d^27) :
    (j+1)^27 ≤ 2^121*(m+d)^26 := by
  by_cases sm : j<32
  · exact (Nat.pow_le_pow_left (show j+1≤32 by omega) 27).trans
      ((show 32^27≤2^121*2^26 by decide).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show 2≤m+d by omega) 26)))
  have est : j^26 ≤ 2^119*m^25*d := by
    by_contra! high
    have h1 := Nat.pow_lt_pow_left high (show 27 ≠ 0 by decide)
    have h2 := Nat.pow_le_pow_left hj 26
    have h3 := Nat.mul_le_mul_left (2^3146*m^675) hmd.le
    apply (not_le.mpr h1)
    calc
      (j^26)^27 = (j^27)^26 := by rw [←pow_mul,←pow_mul]
      _ ≤ (2^121*m^26)^26 := h2
      _ = (2^3146*m^675)*m := by
        rw [mul_pow,←pow_mul,←pow_mul,mul_assoc,←pow_succ]
      _ ≤ (2^3146*m^675)*(2^67*d^27) := h3
      _ = (2^119*m^25*d)^27 := by
        rw [mul_mul_mul_comm,←pow_add,mul_pow,mul_pow,←pow_mul,←pow_mul,mul_assoc]
  have e := (power_step m d 25).1
  norm_num at e
  nlinarith only [differential (j:=j) (by omega),hj,est,
    Nat.mul_le_mul_left (2^121) e,Nat.zero_le (m^25*d)]

theorem sample (s : Finset ℕ) (rare : ∀ i ∈ s, Rare i) (bound : ∀ i ∈ s, i≤X) :
    s.card^27 ≤ 2^121*X^26 := by
  induction s using Finset.induction_on_max generalizing X with
  | empty => simp
  | insert x s hx ih =>
    have h : x ∉ s := fun v => (lt_irrefl x) (hx x v)
    have rx := rare x (mem_insert_self _ _)
    have rs : ∀ i ∈ s, Rare i := fun i hi => rare i (mem_insert_of_mem hi)
    have hi := bound x (mem_insert_self _ _)
    rw [card_insert_of_notMem h]
    apply le_trans _ (Nat.mul_le_mul_left (2^121) (Nat.pow_le_pow_left hi 26))
    by_cases hn : s.Nonempty
    · let m := s.max' hn
      have hm : m ∈ s := s.max'_mem hn
      have hl : m<x := hx m hm
      have a := ih (X:=m) rs (fun i h => s.le_max' i h)
      have b := step a (rs m hm).pos (Nat.sub_pos_of_lt hl)
        (separation (rs m hm) rx hl)
      rw [Nat.add_sub_of_le hl.le] at b
      exact b
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simpa using
      ((show (1:ℕ) ≤ 2^121*1^26 by decide).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rx.pos 26)))

def count (X : ℕ) : ℕ := ((range (X+1)).filter Rare).card

theorem effective (X : ℕ) : (count X)^27 ≤ 2^121*X^26 := by
  apply sample
  · exact fun _ h => (mem_filter.mp h).2
  exact fun _ h => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1)

theorem density_zero (L X : ℕ) (h : 2^121*L^27<X) : L*count X<X := by
  by_contra! hn
  have e := Nat.pow_le_pow_left hn 27
  have p : 0<X := by omega
  nlinarith only [e,Nat.mul_le_mul_left (L^27) (effective X),
    Nat.mul_lt_mul_of_pos_right h (pow_pos p 26)]

#print axioms sample
#print axioms effective
#print axioms density_zero
end Rare
end PowerBound

namespace EulerBrick
variable {a b c : ℕ+} {p m : ℕ}

theorem IsPerfectCuboid.rare_cofactor (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (u : ℕ+) (hu : u = a ∨ u = b ∨ u = c)
    (hp : p.Prime) (ha : normalizedEdge u = p*m) (hm : m < p) :
    p = Nat.sqrt (2*m^2) ∧ PowerBound.Rare m := by
  have e := (h.all_edge_prime_alternative hprim u hu hp ha).resolve_left (not_le.mpr hm)
  exact ⟨e.floor,e.rare⟩

end EulerBrick
#print axioms EulerBrick.IsPerfectCuboid.rare_cofactor
