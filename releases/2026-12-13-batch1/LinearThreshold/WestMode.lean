module
public import WestBasics

@[expose] public section
namespace West
open Finset

def term (a b n j : ℕ) := n.choose j * (a^j * b^(n-j))

theorem term_sum (a b n : ℕ) : (∑ j ∈ range (n+1), term a b n j) = (a+b)^n := by
  let s := (univ : Finset (Fin n)).powerset
  have hm : ∀ D ∈ s, D.card ∈ range (n+1) := by
    intro D _
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ D))
  have h := sum_fiberwise_of_maps_to' (g := fun D : Finset (Fin n) => D.card) hm (fun j => a^j * b^(n-j))
  unfold term
  simpa only [s, sum_const,smul_eq_mul, ← powersetCard_eq_filter,card_powersetCard,
    card_univ,Fintype.card_fin] using h.trans (by
      simpa only [s,card_univ,Fintype.card_fin] using sum_pow_mul_eq_add_pow a b (univ : Finset (Fin n)))

theorem term_next (a b n j : ℕ) (h : j < n) :
    term a b n (j+1) * ((j+1) * b) = term a b n j * ((n-j) * a) := by
  have hc := Nat.choose_succ_right_eq n j
  have hp : b^(n-(j+1))*b = b^(n-j) := by
    rw [← pow_succ, show n-(j+1)+1 = n-j by omega]
  unfold term
  rw [pow_succ a]
  calc
    _ = (n.choose (j+1) * (j+1)) * (a^j * a) * (b^(n-(j+1))*b) := by ring
    _ = _ := by rw [hc,hp];ring

theorem term_max (a b N : ℕ) (hb : 0 < b) (j : ℕ) (hj : j ≤ (a+b)*N) :
    term a b ((a+b)*N) j ≤ term a b ((a+b)*N) (a*N) := by
  let n := (a+b)*N
  have he : n = a*N+b*N := add_mul _ _ _
  change term a b n j ≤ term a b n (a*N)
  change j ≤ n at hj
  rcases le_total j (a*N) with h|h
  · clear hj
    induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      apply le_trans _ ih
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos j) hb)
      rw [term_next a b n j (by omega)]
      apply Nat.mul_le_mul_left
      calc
        _ ≤ a*N*b := Nat.mul_le_mul_right b hj
        _ = b*N*a := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj' ih =>
      apply le_trans _ (ih (by omega))
      apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.succ_pos j) hb)
      rw [term_next a b n j (by omega)]
      apply Nat.mul_le_mul_left
      calc
        _ ≤ b*N*a := Nat.mul_le_mul_right a (by omega)
        _ = a*N*b := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

theorem choose_raise {n i j : ℕ} (h : i ≤ j) (hj : j ≤ n/2) :
    n.choose i ≤ n.choose j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    exact le_trans (ih (by omega)) (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem mode_bound (a b N t : ℕ) (hb : 0 < b) (ht : a*N ≤ t) (h₂ : t ≤ ((a+b)*N)/2) :
    (a+b)^((a+b)*N) ≤ ((a+b)*N+1) * (((a+b)*N).choose t) * (a^(a*N)*b^(b*N)) := by
  rw [← term_sum]
  have he : (a+b)*N-a*N = b*N := by rw [add_mul,Nat.add_sub_cancel_left]
  have h := sum_le_card_nsmul (range ((a+b)*N+1)) (term a b ((a+b)*N))
    (term a b ((a+b)*N) (a*N)) (fun j hj => term_max a b N hb j (Nat.le_of_lt_succ (mem_range.mp hj)))
  apply le_trans h
  simp only [card_range,smul_eq_mul,term,he]
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (choose_raise ht h₂))

end West
