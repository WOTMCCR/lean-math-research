module
public import WestGeometry
public import WestNumbers

@[expose] public section
namespace West
open Finset
set_option linter.unusedSectionVars false
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "V" => I × J
local notation "Perm" => Equiv.Perm V


theorem weighted_select {d t K a b : ℕ} (hk₀ : 0 < K)
    (hk : 2 * Fintype.card J * ((d+1) * Fintype.card J) ≤ K)
    (hn : K < Fintype.card V) (hj : 1 < Fintype.card J)
    (hnum :
      (loss (Fintype.card V) K *
        ((a+b)^Fintype.card J - b^Fintype.card J)^Fintype.card I)^(d+1) <
      ((Fintype.card V).choose t)^d * (a^t*b^(Fintype.card V-t))^(d+1)) :
    ∃ P : Finset Perm, P.card = d+1 ∧ clear P ∧ survivors t P = ∅ := by
  apply select_none d t K hk₀ hk hn hj
  apply Nat.lt_of_mul_lt_mul_right
  apply lt_of_le_of_lt _ hnum
  rw [← mul_pow,mul_assoc]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (wt_bound _ _ _)) _

set_option exponentiation.threshold 40000
theorem weight33 (N : ℕ) (hi : Fintype.card I = 170*N) (hj : Fintype.card J = 33) :
    (good I J (246*N)).card * (40^5364)^N ≤ ((41^33-40^33)^170)^N := by
  have hv : Fintype.card V = 5610*N := by rw [Fintype.card_prod,hi,hj]; omega
  have hw := wt_bound (I := I) (J := J) (246*N) 1 40
  rw [hv,hi,hj,one_pow,one_mul,show 5610*N-246*N=5364*N by omega,
    show (1:ℕ)+40=41 by decide, pow_mul 40 5364 N,pow_mul _ 170 N] at hw
  exact hw

theorem mode33 (N : ℕ) :
    (935^5610)^N ≤ (5610*N+1)*((5610*N).choose (246*N))*(41^246*894^5364)^N := by
  have hC := mode_bound 41 894 (6*N) (246*N) (by decide) (by omega) (by omega)
  rw [show (41:ℕ)+894=935 by decide,show 935*(6*N)=5610*N by omega,
      show 41*(6*N)=246*N by omega,show 894*(6*N)=5364*N by omega,
      pow_mul _ 5610 N,pow_mul _ 246 N,pow_mul _ 5364 N, ← mul_pow] at hC
  exact hC

theorem scalar33 (N B : ℕ) (hN : 67108864 ≤ N)
    (hw : B * (40^5364)^N ≤ ((41^33-40^33)^170)^N) :
    (loss (5610*N) 34848 * B)^16 < ((5610*N).choose (246*N))^15 := by
  exact exponential_test hw (mode33 N) exact_slack (overhead N hN)
    (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)) (Nat.choose_pos (by omega))

theorem bound33 {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (N : ℕ) (hN : 67108864 ≤ N) (hi : Fintype.card I = 170*N) (hj : Fintype.card J = 33) :
    ∃ P : Finset (Equiv.Perm (I × J)), P.card = 16 ∧ clear P ∧ survivors (246*N) P = ∅ := by
  have hv : Fintype.card (I × J) = 5610*N := by rw [Fintype.card_prod,hi,hj]; omega
  apply select_none 15 (246*N) 34848 (by decide) (by rw [hj])
    (by rw [hv];omega) (by omega)
  rw [hv,show (15:ℕ)+1=16 by decide]
  exact scalar33 N _ hN (weight33 N hi hj)

end West

