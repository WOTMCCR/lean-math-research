module
public import WestApply

@[expose] public section
namespace West

theorem square_lt_pow (b : ℕ) (hb : 5 ≤ b) : b*b < 2^b := by
  induction b,hb using Nat.le_induction with
  | base => decide
  | succ b hb ih =>
    have he := Nat.mul_le_mul_right b hb
    rw [pow_succ, add_mul, mul_add, mul_one, one_mul]
    omega

theorem scale (u K d L : ℕ) :
    ∃ N : ℕ, L < N ∧ (loss (u*N) K)^(d+1) * (u*N+1)^d < 2^N := by
  let p := (1+2*K)*(d+1)+d
  let b := 5+2*p+u+L
  have hx := square_lt_pow b (by unfold b;omega)
  have hb : 5 ≤ b := by unfold b;omega
  have hs : b < 2^b := lt_of_le_of_lt (Nat.le_mul_of_pos_right b (by omega)) hx
  let N := 2^b
  have hn : u*N+1 ≤ 2^(2*b) := by
    rw [two_mul,pow_add]
    apply le_trans (show u*N+1 ≤ (u+1)*N by rw [add_mul,one_mul]; unfold N; omega)
    exact Nat.mul_le_mul_right _ (by unfold b at *;omega)
  have hL : loss (u*N) K ≤ 2^((2*b)*(1+2*K)) := by
    rw [loss,mul_add,mul_one,pow_add,←mul_assoc (2*b) 2 K, pow_mul 2 (2*b*2) K]
    apply Nat.mul_le_mul
    · exact le_trans (by omega : 2 ≤ b) (le_trans hs.le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
    · apply Nat.pow_le_pow_left
      rw [mul_two,pow_add]
      apply le_trans _ (Nat.mul_le_mul hn hn)
      rw [add_mul,mul_add,one_mul,mul_one]
      omega
  refine ⟨N,by unfold N; unfold b at *;omega,?_⟩
  apply lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left hL (d+1)) (Nat.pow_le_pow_left hn d))
  rw [← pow_mul, ← pow_mul, ← pow_add, mul_assoc (2*b), ← mul_add]
  apply Nat.pow_lt_pow_right (by decide)
  change 2*b*p < 2^b
  rw [mul_comm 2 b,mul_assoc]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left b (by unfold b;omega)) hx

def Certificate (k M t d b : ℕ) : Prop :=
  2*((((b+1)^k-b^k)^M)^(d+1) * (t^t*(k*M-t)^(k*M-t))^d) ≤
    (b^(k*M-t))^(d+1) * ((k*M)^(k*M))^d

theorem scaled_classes (k M t d b L : ℕ) (hk : 1 < k) (hu : 0 < k*M)
    (ht : 2*t ≤ k*M) (hb : 0 < b) (hc : Certificate k M t d b) :
    ∃ N : ℕ, L < N ∧ ∃ P : Finset (Equiv.Perm (Fin (M*N) × Fin k)),
      P.card = d+1 ∧ clear P ∧ survivors (t*N) P = ∅ := by
  let K := 2*k*((d+1)*k)
  have hK : 0 < K := Nat.mul_pos (Nat.mul_pos (by decide) (by omega))
    (Nat.mul_pos (Nat.succ_pos d) (by omega))
  obtain ⟨N,hN,hpoly⟩ := scale (k*M) K d (L+K)
  refine ⟨N,by omega,?_⟩
  have hv : Fintype.card (Fin (M*N) × Fin k) = k*M*N := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin];ring
  have hg := Nat.mul_le_mul_right N ht
  rw [mul_assoc] at hg
  apply select_none d (t*N) K hK (by rw [Fintype.card_fin])
    (by rw [hv]; exact lt_of_lt_of_le (by omega : K < N) (Nat.le_mul_of_pos_left N hu))
    (by simpa using hk)
  rw [hv]
  have hw := wt_bound (I := Fin (M*N)) (J := Fin k) (t*N) 1 b
  rw [hv,Fintype.card_fin,Fintype.card_fin,one_pow,one_mul,add_comm 1 b,
    ← Nat.sub_mul,pow_mul _ (k*M-t) N,pow_mul _ M N] at hw
  have hC := mode_bound t (k*M-t) N (t*N) (by omega) le_rfl
    (by rw [Nat.add_sub_of_le (by omega : t ≤ k*M)];omega)
  rw [Nat.add_sub_of_le (by omega : t ≤ k*M),pow_mul _ (k*M) N,
    pow_mul _ t N,pow_mul _ (k*M-t) N,← mul_pow] at hC
  unfold Certificate at hc
  exact exponential_test hw hC hc hpoly (Nat.pow_pos hb) (Nat.pow_pos hu) (Nat.choose_pos (by omega))

end West
