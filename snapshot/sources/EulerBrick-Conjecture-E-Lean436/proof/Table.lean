import Exclude

set_option autoImplicit false
set_option maxHeartbeats 3500000

namespace PrimeBrick.Cert

abbrev Row := ℕ × ℕ × ℕ

def checks : ℕ → List Row → Bool
  | _, [] => true
  | i, (t,q,e) :: rows => decide (good ((2*i+3)^2) t q e) && checks (i+1) rows

def Covered (l h : ℕ) : Prop :=
  ∀ i, l ≤ i → i < h → ∃ t q e, good ((2*i+3)^2) t q e

theorem combine {l m h : ℕ} (a : Covered l m) (b : Covered m h) : Covered l h := by
  intro i hi hi'
  exact if hc : i < m then a i hi hc else b i (by omega) hi'

theorem checked {l : ℕ} {rows : List Row} (h : checks l rows = true) :
    Covered l (l + rows.length) := by
  induction rows generalizing l with
  | nil => intro i hi hi'; simp at hi'; omega
  | cons r rs ih =>
    rcases r with ⟨t,q,e⟩
    rw [checks, Bool.and_eq_true, decide_eq_true_eq] at h
    intro i hi hi'
    rw [List.length_cons] at hi'
    rcases hi.eq_or_lt with rfl|hlt
    · exact ⟨t,q,e,h.1⟩
    · exact ih h.2 i (by omega) (by omega)

end PrimeBrick.Cert
