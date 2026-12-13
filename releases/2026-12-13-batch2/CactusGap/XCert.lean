module
public import XCosts

@[expose] public section
namespace CGap
open Finset SimpleGraph


set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

def firstTest (a : Ink) (i j : Side) : Bool :=
  decide (single a i j + (beginHue a).loss i j = single a .lit .lit)

def checkStep (s : Hue) (a : Ink) (i j : Side) : Bool :=
  let out := (paint s a).1.loss i j
  let gain := (paint s a).2
  let avail := s.loss i .lit
  let need := s.loss i (requirePrev a j)
  decide (out ≤ gain + avail ∧
    (fitsLast a j = true → out+1 ≤ gain + need) ∧
    (out = gain + avail ∨ (fitsLast a j = true ∧ out+1 = gain + need)))

def tri (g : Side → Bool) : Bool := g .lit && g .dark && g .fixed
def quad (g : Ink → Bool) : Bool := g .lock && g .two && g .one && g .free

lemma unpack3 {g : Side → Bool} (h : tri g = true) (i : Side) : g i = true := by
  simp only [tri,Bool.and_eq_true] at h
  cases i
  exact h.1.1
  exact h.1.2
  exact h.2

lemma unpack4 {g : Ink → Bool} (h : quad g = true) (i : Ink) : g i = true := by
  simp only [quad,Bool.and_eq_true] at h
  cases i
  exact h.1.1.1
  exact h.1.1.2
  exact h.1.2
  exact h.2

lemma first_rule (a : Ink) (i j : Side) :
    single a i j + (beginHue a).loss i j = single a .lit .lit := by
  have h : quad (fun b => tri (fun l => tri (firstTest b l))) = true := by decide +kernel
  exact of_decide_eq_true (unpack3 (unpack3 (unpack4 h a) i) j)

lemma step_ok (s : Hue) :
    quad (fun a => tri (fun i => tri (checkStep s a i))) = true := by
  cases s <;> decide +kernel

lemma step_rule (s : Hue) (a : Ink) (i j : Side) :
    let out := (paint s a).1.loss i j
    let gain := (paint s a).2
    let avail := s.loss i .lit
    let need := s.loss i (requirePrev a j)
    out ≤ gain + avail ∧
      (fitsLast a j = true → out+1 ≤ gain + need) ∧
      (out = gain + avail ∨ (fitsLast a j = true ∧ out+1 = gain + need)) := by
  exact of_decide_eq_true (unpack3 (unpack3 (unpack4 (step_ok s) a) i) j)

def Sig.fits : Sig → ℕ → Prop
| .force, _ => False
| .zero, n => n = 0
| .one, n => n ≤ 1
| .pair, n => n ≤ 2

def signalOf (s : Hue) : Sig :=
  if s.loss .dark .dark ≠ 0 then .force
  else if s.loss .fixed .fixed = 0 then .pair
  else if s.loss .fixed .dark = 0 ∨ s.loss .dark .fixed = 0 then .one
  else .zero

lemma hue_info (s : Hue) : s.loss .lit .lit = 0 ∧ s.info.1 = signalOf s := by
  cases s <;> decide +kernel

end CGap
