module
public import ThetaCycles
public import ThetaDegrees

@[expose] public section

namespace Equality
open Finset SimpleGraph Total
variable {V : Type*} {G : SimpleGraph V} [Fintype V]
  {T : Theta G} {p q r : Fin 3} {t i j d : ℕ}

namespace Theta

lemma address (T : Theta G) (hi : i ≤ (T.arm p).k) (hj : j ≤ (T.arm q).k)
    (he : (T.arm p).val i = (T.arm q).val j) :
    (p = q ∧ i = j) ∨ (i = 0 ∧ j = 0) ∨ (i = (T.arm p).k ∧ j = (T.arm q).k) := by
  by_cases hp : p = q
  · subst q
    exact .inl ⟨rfl,(T.arm p).inj _ hi _ hj he⟩
  right
  by_cases h : i = 0
  · subst i
    rw [(T.arm p).start] at he
    exact .inl ⟨rfl,(T.arm q).inj _ hj _ (Nat.zero_le _) (he.symm.trans (T.arm q).start.symm)⟩
  by_cases h' : i = (T.arm p).k
  · subst i
    rw [(T.arm p).last] at he
    exact .inr ⟨rfl,(T.arm q).inj _ hj _ (le_refl _) (he.symm.trans (T.arm q).last.symm)⟩
  exact (away ⟨_,by omega,by omega,rfl⟩ hp hj he).elim

lemma lift_paint (T : Theta G) (f : Fin 3 → ℕ → Bool)
    (ha : ∀ p q, f p 0 = f q 0)
    (hb : ∀ p q, f p (T.arm p).k = f q (T.arm q).k) :
    ∃ c : V → Bool, ∀ p i, i ≤ (T.arm p).k → c ((T.arm p).val i) = f p i := by
  classical
  let c := fun x => decide (∃ p i, i ≤ (T.arm p).k ∧ (T.arm p).val i = x ∧ f p i = true)
  refine ⟨c,?_⟩
  intro p i hi
  apply Bool.eq_iff_iff.mpr
  simp only [c,decide_eq_true_eq]
  constructor
  · rintro ⟨q,j,hj,he,hf⟩
    rcases T.address hi hj he.symm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hf
    · rwa [ha p q]
    · rwa [hb p q]
  · exact fun hf => ⟨p,i,hi,rfl,hf⟩

/-- Move one of the two period-four defects to the target (r,t).
Toggling only the other parity leaves endpoint variables unchanged. -/
def flipAt (r : Fin 3) (t : ℕ) (p : Fin 3) (i : ℕ) : Bool :=
  decide (p = r ∧ ((t%2 = 0 ∧ i%2 = 1 ∧ i < t) ∨
    (t%2 = 1 ∧ i%2 = 0 ∧ t < i)))

def tone (r : Fin 3) (t : ℕ) (p : Fin 3) (i : ℕ) : Bool :=
  if flipAt r t p i then !(period 0 i) else period 0 i

lemma tone_zero (r p : Fin 3) (t : ℕ) : tone r t p 0 = true := by
  simp [tone,flipAt,period]

lemma tone_last (hu : T.uniform d) (hd : d = 1 ∨ d = 3) (p : Fin 3)
    (ht : t ≤ (T.arm r).k) :
    tone r t p (T.arm p).k = period 0 d := by
  have hp := hu p
  have hf : flipAt r t p (T.arm p).k ≠ true := by
    simp only [ne_eq,flipAt,decide_eq_true_eq]
    rintro ⟨rfl,hh⟩
    omega
  rw [tone,ite_eq_right hf]
  apply Bool.eq_iff_iff.mpr
  simp only [period,decide_eq_true_eq]
  omega

lemma tone_step (hi : 0 < i) (hne : p ≠ r ∨ i ≠ t) :
    tone r t p (i-1) ≠ tone r t p (i+1) := by
  have he : flipAt r t p (i-1) = flipAt r t p (i+1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [flipAt,decide_eq_true_eq]
    by_cases hp : p = r
    · simp only [hp,true_and]
      have hh := hne.resolve_left (not_not.mpr hp)
      omega
    · simp [hp]
  have hne' : period 0 (i-1) ≠ period 0 (i+1) := by
    intro h
    have := Bool.eq_iff_iff.mp h
    simp only [period,decide_eq_true_eq] at this
    omega
  unfold tone
  rw [he]
  split <;> simp [hne']

lemma tone_first (ht : 0 < t) (he : t%2 = 0) (hp : p ≠ r) :
    tone r t r 1 ≠ tone r t p 1 := by
  have : 1 < t := by omega
  simp [tone,flipAt,he,hp,this,period]

lemma tone_end (hu : T.uniform d) (hd : d = 1 ∨ d = 3) (ht : t < (T.arm r).k)
    (he : t%2 = 1) (hp : p ≠ r) :
    tone r t r ((T.arm r).k-1) ≠ tone r t p ((T.arm p).k-1) := by
  have hr := hu r
  have hh := hu p
  have h₁ : flipAt r t r ((T.arm r).k-1) = true := by
    simp only [flipAt,decide_eq_true_eq]
    exact ⟨trivial,.inr ⟨he,by omega,by omega⟩⟩
  have h₂ : flipAt r t p ((T.arm p).k-1) ≠ true := by simp [flipAt,hp]
  have h₃ : period 0 ((T.arm r).k-1) = period 0 ((T.arm p).k-1) := by
    apply Bool.eq_iff_iff.mpr
    simp only [period,decide_eq_true_eq]
    omega
  simp [tone,h₁,h₂,h₃]

lemma lift_tone (hu : T.uniform d) (hd : d = 1 ∨ d = 3)
    (ht : t ≤ (T.arm r).k) :
    ∃ c : V → Bool, ∀ p i, i ≤ (T.arm p).k → c ((T.arm p).val i) = tone r t p i := by
  apply T.lift_paint
  · intros;rw [tone_zero,tone_zero]
  · intro p q
    rw [tone_last hu hd p ht,tone_last hu hd q ht]

end Theta
end Equality
