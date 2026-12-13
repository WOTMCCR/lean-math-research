module
public import WestBasics

@[expose] public section
namespace West

theorem bernoulli_up (x d n : ℕ) :
    x^n * (x+n*d) ≤ (x+d)^n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = (x^n * (x+n*d))*x + x^n * d*x := by ring
      _ ≤ ((x+d)^n*x)*x + (x+d)^n*d*x :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ih)
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)))
      _ = _ := by ring

theorem bernoulli_down (x d n : ℕ) :
    (x+d)^n * (x+d) ≤ x^n * (x+d) + n*d*(x+d)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ((x+d)^n*(x+d))*x + d*(x+d)^(n+1) := by ring
      _ ≤ (x^n * (x+d) + n*d*(x+d)^n)*x + d*(x+d)^(n+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
      _ ≤ (x^n*(x+d))*x + (n*d*(x+d)^n)*(x+d) + d*(x+d)^(n+1) := by
        rw [add_mul]
        exact Nat.add_le_add_right (Nat.add_le_add_left
          (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) _) _
      _ = _ := by ring

theorem upper_step (m : ℕ) (hm : 0 < m) :
    (m+2)^(m+2)*m^(m+1) ≤ (m+1)^(m+1)*(m+1)^(m+2) := by
  let X := m*(m+2)
  have hx : 0 < X := Nat.mul_pos hm (by omega)
  have he : X+1 = (m+1)*(m+1) := by unfold X;ring
  have hb := bernoulli_up X 1 (m+1)
  rw [he] at hb
  apply Nat.le_of_mul_le_mul_right _ hx
  calc
    _ = X^(m+1)*((m+2)*X) := by unfold X;rw [mul_pow];ring
    _ ≤ X^(m+1)*((X+(m+1)*1)*(m+1)) := by
      apply Nat.mul_le_mul_left
      exact le_trans (Nat.le_add_right _ 1) (le_of_eq (by unfold X;ring))
    _ = (X^(m+1)*(X+(m+1)*1))*(m+1) := by ring
    _ ≤ _ := le_trans (Nat.mul_le_mul_right _ hb) (le_of_eq (by rw [mul_pow];ring))

theorem lower_step (m : ℕ) :
    (m+3)^m*(m+1)^(m+1) ≤ (m+4)^(m+1)*m^m := by
  let X := m*(m+4)
  let Y := (m+1)*(m+3)
  have hy : 0 < Y := Nat.mul_pos (by omega) (by omega)
  have hb := bernoulli_down X 3 m
  rw [show X+3 = Y by unfold X Y; ring] at hb
  apply Nat.le_of_mul_le_mul_right _ hy
  apply Nat.le_of_add_le_add_right (b := m*3*Y^m*(m+4))
  calc
    _ = Y^m*(Y*(m+1) + m*3*(m+4)) := by unfold Y;rw [mul_pow];ring
    _ ≤ Y^m*(Y*(m+4)) := by
      apply Nat.mul_le_mul_left
      exact le_trans (Nat.le_add_right _ 9) (le_of_eq (by unfold Y;ring))
    _ = (Y^m*Y)*(m+4) := by ring
    _ ≤ _ := le_trans (Nat.mul_le_mul_right _ hb) (le_of_eq (by unfold X;rw [mul_pow];ring))

theorem upper_all (m : ℕ) (hm : 50 ≤ m) : 4*(m+1)^m ≤ 11*m^m := by
  have h : 4*(m+1)^(m+1) ≤ 11*m^(m+1) := by
    induction m,hm using Nat.le_induction with
    | base => decide +kernel
    | succ m hm ih =>
      apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < m by omega) (n := m+1))
      calc
        _ = 4*((m+2)^(m+2)*m^(m+1)) := by ring
        _ ≤ 4*((m+1)^(m+1)*(m+1)^(m+2)) := Nat.mul_le_mul_left _ (upper_step _ (by omega))
        _ = (4*(m+1)^(m+1))*(m+1)^(m+2) := by ring
        _ ≤ _ := le_trans (Nat.mul_le_mul_right _ ih) (le_of_eq (by ring))
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m by omega)
  rw [pow_succ,pow_succ] at h
  exact le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) (by simpa only [mul_assoc] using h)

theorem lower_all (m : ℕ) (hm : 97 ≤ m) : 18*m^m ≤ (m+3)^m := by
  induction m,hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (show 0 < m by omega) (n := m))
    calc
      _ = (18*m^m)*(m+1)^(m+1) := by ring
      _ ≤ (m+3)^m*(m+1)^(m+1) := Nat.mul_le_mul_right _ ih
      _ ≤ _ := lower_step m

end West
