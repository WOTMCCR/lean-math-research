import Digits
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace PrimeBrick.Cert

variable {P q n j t e : ℕ}

def binary {α : Type} (one base : α) (mul : α → α → α) : ℕ → ℕ → α
  | 0, _ => one
  | k+1, x =>
    if x = 0 then one else
    let r := binary one base mul k (x/2)
    let s := mul r r
    if x % 2 = 0 then s else mul s base

theorem binary_ok {α : Type} {one base : α} {mul : α → α → α}
    (good : ℕ → α → Prop) (h0 : good 0 one) (h1 : good 1 base)
    (hs : ∀ {m n r s}, good m r → good n s → good (m+n) (mul r s))
    {k n : ℕ} (hn : n < 2^k) : good n (binary one base mul k n) := by
  induction k generalizing n with
  | zero =>
    simp at hn
    rw [hn, binary]
    exact h0
  | succ k ih =>
    rw [pow_succ] at hn
    rw [binary]
    by_cases h : n = 0
    · subst n
      simpa using h0
    rw [ite_eq_right h]
    have hv := ih (n := n/2) (by omega)
    by_cases he : n%2 = 0
    · rw [ite_eq_left he]
      have hh := hs hv hv
      rw [show n/2+n/2 = n by omega] at hh
      exact hh
    · rw [ite_eq_right he]
      have hh := hs (hs hv hv) h1
      rw [show n/2+n/2+1 = n by omega] at hh
      exact hh

theorem mod_cast_z (n q : ℕ) : ((n%q : ℕ) : ZMod q) = n := by
  rw [ZMod.natCast_eq_natCast_iff]
  exact Nat.mod_mod n q

def mpow (q a n : ℕ) : ℕ :=
  binary 1 a (fun x y => (x*y)%q) 32 n % q

theorem mpow_ok [NeZero q] {a : ℕ} (hn : n < 2^32) :
    mpow q a n = ((a : ZMod q)^n).val := by
  have h : ((a : ZMod q)^n) = (binary 1 a (fun x y => (x*y)%q) 32 n : ℕ) := by
    apply binary_ok (fun n b => (a : ZMod q)^n = (b : ℕ)) _ _ _ hn
    · simp
    · simp
    · intro u v r s hu hv
      rw [pow_add, hu, hv, mod_cast_z, Nat.cast_mul]
  rw [h, ZMod.val_natCast]
  rfl

abbrev Pair := ℕ × ℕ

def prod (P q : ℕ) (a b : Pair) : Pair :=
  ((a.1*b.1+P*(P+1)*a.2*b.2)%q, (a.1*b.2+a.2*b.1)%q)

def fast (P q n : ℕ) : Pair :=
  binary (1,0) (2*P+1,2) (prod P q) 32 n

def cw (P q n : ℕ) : ℕ := (fast P q n).1 + (P+1)*(fast P q n).2

def U (P q n : ℕ) : ZMod q := (u (P : ℤ) n : ℤ)
def W (P q n : ℕ) : ZMod q := (w (P : ℤ) n : ℤ)

def Acts (P q n : ℕ) (r : Pair) : Prop := ∀ j,
  U P q (j+n) = r.1 * U P q j + (P : ZMod q)*r.2 * W P q j ∧
  W P q (j+n) = r.1 * W P q j + ((P : ZMod q)+1)*r.2 * U P q j

theorem fast_ok (P q : ℕ) (hn : n < 2^32) : Acts P q n (fast P q n) := by
  apply binary_ok (Acts P q) _ _ _ hn
  · intro j
    simp
  · intro j
    unfold U W
    rw [u_succ, w_succ]
    push_cast
    constructor <;> ring
  · intro m n a b ha hb j
    obtain ⟨ha1,ha2⟩ := ha j
    obtain ⟨hb1,hb2⟩ := hb (j+m)
    rw [← Nat.add_assoc, hb1, hb2, ha1, ha2]
    simp only [prod, mod_cast_z, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    constructor <;> ring

theorem cw_ok (P q : ℕ) (hn : n < 2^32) : W P q n = (cw P q n : ZMod q) := by
  have h := (fast_ok P q hn 0).2
  rw [Nat.zero_add, show W P q 0 = 1 by simp [W,w_zero],
    show U P q 0 = 1 by simp [U,u_zero]] at h
  rw [h]
  simp [cw]

theorem repeat_period (hn : n < 2^32) (hp : fast P q n = (1,0))
    (j r : ℕ) : W P q (j+n*r) = W P q j := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := (fast_ok P q hn (j+n*r)).2
    rw [hp] at h
    rw [Nat.mul_succ, ← Nat.add_assoc, h]
    simp [ih]

def base (P : ℕ) : ℕ := (3*P+1)/2
def step (P : ℕ) : ℕ := 2*P

def good (P t q e : ℕ) : Prop :=
  0 < t ∧ 1 < q ∧ step P*t < 2^32 ∧ 4*e < 2^32 ∧
  fast P q (step P*t) = (1,0) ∧ mpow q P (4*e) = 1 ∧
  ∀ r : Fin t,
    mpow q ((P-1)*cw P q (base P+step P*r.val)+2) e ≠ mpow q (P+1) e

instance (P t q e : ℕ) : Decidable (good P t q e) := by unfold good; infer_instance

example : good (3^2) 1 13 3 := by decide +kernel
example : good (313^2) 6 1585033 66043 := by decide +kernel

end PrimeBrick.Cert
