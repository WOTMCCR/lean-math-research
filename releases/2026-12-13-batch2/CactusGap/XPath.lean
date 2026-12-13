module
public import GapTools
public import XCert

@[expose] public section
namespace CGap
open Finset SimpleGraph


variable {b b' : ℕ → Bool} {n i : ℕ} {l r : Side} {c : ℕ → Ink}

def lamp (a : Bool) : ℕ := if a then 1 else 0
def dim (a : Bool) : ℕ := if a then 0 else 1

def dots (b : ℕ → Bool) (n : ℕ) : ℕ := ∑ i ∈ range (n+1), dim (b i)

def Valid (c : ℕ → Ink) (b : ℕ → Bool) (n : ℕ) (l r : Side) : Prop :=
  ∀ i ≤ n, b i = false →
    (i = 0 → l ≠ .fixed) ∧ (i = n → r ≠ .fixed) ∧
    (c i).owed ≤ (if i = 0 then l.lamp else lamp (b (i-1))) +
      (if i = n then r.lamp else lamp (b (i+1)))

lemma dot_eq (h : ∀ i ≤ n, b i = b' i) : dots b n = dots b' n := by
  exact sum_congr rfl (fun i hi => by rw [h i (by have := mem_range.mp hi;omega)])

lemma Valid.swap (hv : Valid c b n l r) (h : ∀ i ≤ n, b i = b' i) : Valid c b' n l r := by
  intro i hi he
  have hh := hv i hi ((h i hi).trans he)
  rw [← h (i-1) (by omega)]
  by_cases e : i = n
  · rw [ite_eq_left e] at hh ⊢
    exact hh
  · rw [← h (i+1) (by omega)]
    exact hh

lemma dots_succ (b : ℕ → Bool) (n : ℕ) :
    dots b (n+1) = dots b n + dim (b (n+1)) := sum_range_succ _ _

lemma fix_right : Valid c b n l .fixed ↔ Valid c b n l .dark ∧ b n = true := by
  have ew : b n = false → b n ≠ true := by simp +contextual
  constructor
  · intro hv
    refine ⟨?_,?_⟩
    · intro i hi he
      obtain ⟨a,_,d⟩ := hv i hi he
      exact ⟨a,by simp,d⟩
    · cases e : b n
      · exact ((hv n le_rfl e).2.1 rfl rfl).elim
      · rfl
  · rintro ⟨hv,h⟩ i hi he
    obtain ⟨a,_,d⟩ := hv i hi he
    exact ⟨a,fun e => (ew (e ▸ he) h).elim,d⟩

lemma fix_left : Valid c b n .fixed r ↔ Valid c b n .dark r ∧ b 0 = true := by
  constructor
  · intro hv
    refine ⟨?_,?_⟩
    · intro i hi he
      obtain ⟨_,a,d⟩ := hv i hi he
      exact ⟨by simp,a,d⟩
    · cases e : b 0
      · exact ((hv 0 (by omega) e).1 rfl rfl).elim
      · rfl
  · rintro ⟨hv,h⟩ i hi he
    obtain ⟨_,a,d⟩ := hv i hi he
    refine ⟨?_,a,d⟩
    rintro rfl
    simp_all

def side (a : Bool) : Side := if a then .lit else .dark

lemma front :
    Valid c b (n+1) l r ↔
    Valid c b n l (side (b (n+1))) ∧
    (b (n+1) = false → r ≠ .fixed ∧ (c (n+1)).owed ≤ lamp (b n) + r.lamp) := by
  have e : (side (b (n+1))).lamp = lamp (b (n+1)) := by
    cases h : b (n+1) <;> rfl
  have hf : side (b (n+1)) ≠ .fixed := by cases b (n+1) <;> decide
  constructor
  · intro h
    constructor
    · intro i hi he
      obtain ⟨a,_,d⟩ := h i (by omega) he
      rw [ite_eq_right (by omega : i ≠ n+1)] at d
      refine ⟨a,fun _ => hf,?_⟩
      by_cases hn : i = n
      · subst i;simpa [e] using d
      · rwa [ite_eq_right hn]
    · intro he
      obtain ⟨_,t,d⟩ := h (n+1) le_rfl he
      exact ⟨t rfl,by simpa using d⟩
  · rintro ⟨h,ht⟩ i hi he
    rcases (show i ≤ n ∨ i = n+1 by omega) with hle|rfl
    · obtain ⟨a,_,d⟩ := h i hle he
      refine ⟨a,by omega,?_⟩
      rw [ite_eq_right (by omega : i ≠ n+1)]
      by_cases hn : i = n
      · subst i
        simpa [e] using d
      · rwa [ite_eq_right hn] at d
    · obtain ⟨a,d⟩ := ht he
      exact ⟨by omega,fun _ => a,by simpa using d⟩

lemma keep_last (h : b (n+1) = true) :
    Valid c b (n+1) l r ↔ Valid c b n l .lit := by simp [front,h,side]

lemma drop_last (h : b (n+1) = false) :
    Valid c b (n+1) l r ↔ fitsLast (c (n+1)) r = true ∧
      Valid c b n l (requirePrev (c (n+1)) r) := by
  rw [front,h]
  simp only [side,Bool.false_eq_true,↓reduceIte,forall_true_left,fitsLast,decide_eq_true_eq,
    requirePrev]
  by_cases hc : (c (n+1)).owed ≤ r.lamp
  · rw [ite_eq_left hc]
    constructor
    · rintro ⟨h₀,h₁,_⟩
      exact ⟨⟨h₁,by omega⟩,h₀⟩
    · rintro ⟨⟨h₁,_⟩,h₀⟩
      exact ⟨h₀,h₁,by omega⟩
  · rw [ite_eq_right hc,fix_right]
    cases b n <;> simp [lamp] <;> grind

end CGap
