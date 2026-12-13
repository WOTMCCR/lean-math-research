module
public import XCert

@[expose] public section
namespace CGap
open Finset SimpleGraph


set_option maxHeartbeats 2800000

def ad (a : Ink) : ℕ := if a = .free then 1 else 0

def hot (d : ℕ) (s : Hue) : ℕ := if d = 3 ∧ s.info.2 = 0 then 1 else 0

def due : Sig → ℕ → ℕ
| .force, d => d-1
| .zero, _ => 2
| .one, _ => 1
| .pair, _ => 0

def Fee (d : ℕ) (s : Hue) : ℕ :=
  if d = 2 then s.pay2 else if d = 3 then s.pay3 else s.pay4 + (d-4)*s.paySlope

def credit (d : ℕ) (a : Ink) := charge d 2 a - 1

def followPure (b : ℕ) (a : Ink) : ℕ :=
  if b < 3 ∧ a = .one then (b+1)%3 else 3

def verify (s : Hue) (a : Ink) : Bool :=
  let t := (paint s a).1
  let z := (paint s a).2
  decide (
    t.pay2 + credit 2 a ≤ s.pay2 + 2*z ∧
    t.pay3 + credit 3 a ≤ s.pay3 + 3*z ∧
    t.pay4 + credit 4 a ≤ s.pay4 + 4*z ∧
    t.paySlope + ad a ≤ s.paySlope + z ∧
    t.info.2 = followPure s.info.2 a)

lemma verified (s : Hue) (a : Ink) : verify s a = true := by
  have h : quad (verify s) = true := by cases s <;> decide +kernel
  exact unpack4 h a

lemma credited (s : Hue) (a : Ink) :
    let t := (paint s a).1
    let z := (paint s a).2
    t.pay2 + credit 2 a ≤ s.pay2 + 2*z ∧
    t.pay3 + credit 3 a ≤ s.pay3 + 3*z ∧
    t.pay4 + credit 4 a ≤ s.pay4 + 4*z ∧
    t.paySlope + ad a ≤ s.paySlope + z ∧
    t.info.2 = followPure s.info.2 a :=
  of_decide_eq_true (verified s a)

lemma init_pay (a : Ink) :
    let s := beginHue a
    let z := single a .lit .lit
    s.pay2 + credit 2 a ≤ 2*z ∧
    s.pay3 + credit 3 a ≤ 3*z ∧
    s.pay4 + credit 4 a ≤ 4*z ∧
    s.paySlope + ad a ≤ z ∧
    s.info.2 = if a = .one then 1 else 3 := by
  cases a <;> decide +kernel

lemma end_pay (s : Hue) :
    due s.info.1 2 ≤ s.pay2 + 1 ∧
    due s.info.1 3 ≤ s.pay3 + 1 + hot 3 s ∧
    due s.info.1 4 ≤ s.pay4 + 1 ∧
    (s.info.1 = .force → 1 ≤ s.paySlope) := by
  cases s <;> decide +kernel

lemma credit_four {d : ℕ} (hd : 4 ≤ d) (a : Ink) :
    credit d a = credit 4 a + (d-4)*ad a := by
  cases a <;> simp [credit,charge,ad] <;> omega

lemma paint_pay {d : ℕ} (hd : 2 ≤ d) (s : Hue) (a : Ink) :
    Fee d (paint s a).1 + credit d a ≤ Fee d s + d * (paint s a).2 := by
  obtain ⟨h2,h3,h4,hs,_⟩ := credited s a
  rcases (show d = 2 ∨ d = 3 ∨ 4 ≤ d by omega) with rfl|rfl|h
  · exact h2
  · exact h3
  rw [credit_four h]
  simp only [Fee,ite_eq_right (by omega : d ≠ 2),ite_eq_right (by omega : d ≠ 3)]
  have hh := Nat.mul_le_mul_left (d-4) hs
  rw [Nat.mul_add,Nat.mul_add] at hh
  rw [show d * (paint s a).2 = 4 * (paint s a).2 + (d-4)*(paint s a).2 from
    (by rw [← Nat.add_mul,show 4+(d-4)=d by omega])]
  omega

lemma begin_pay {d : ℕ} (hd : 2 ≤ d) (a : Ink) :
    Fee d (beginHue a) + credit d a ≤ d * single a .lit .lit := by
  obtain ⟨h2,h3,h4,hs,_⟩ := init_pay a
  rcases (show d = 2 ∨ d = 3 ∨ 4 ≤ d by omega) with rfl|rfl|h
  · exact h2
  · exact h3
  rw [credit_four h]
  simp only [Fee,ite_eq_right (by omega : d ≠ 2),ite_eq_right (by omega : d ≠ 3)]
  have hh := Nat.mul_le_mul_left (d-4) hs
  rw [Nat.mul_add] at hh
  rw [show d * single a .lit .lit = 4 * single a .lit .lit + (d-4)*single a .lit .lit from
    (by rw [← Nat.add_mul,show 4+(d-4)=d by omega])]
  omega

lemma finish_pay {d : ℕ} (hd : 2 ≤ d) (s : Hue) :
    due s.info.1 d ≤ Fee d s + 1 + hot d s := by
  obtain ⟨h2,h3,h4,hs⟩ := end_pay s
  rcases (show d = 2 ∨ d = 3 ∨ 4 ≤ d by omega) with rfl|rfl|h
  · exact h2
  · exact h3
  simp only [Fee,ite_eq_right (by omega : d ≠ 2),ite_eq_right (by omega : d ≠ 3)]
  by_cases e : s.info.1 = .force
  · specialize hs e
    have hh := Nat.mul_le_mul_left (d-4) hs
    rw [Nat.mul_one] at hh
    rw [e,due] at h4 ⊢
    omega
  · cases h' : s.info.1 <;> rw [h'] at h4 e <;> simp only [due] at h4 ⊢ <;> first | exact (e rfl).elim | omega

end CGap
