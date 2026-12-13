module
public import BinaryPatterns

@[expose] public section

namespace Equality
open Finset SimpleGraph Total
variable {n i j : ℕ} {occ : ℕ → Prop}

/-- Double zero, alternate the other even vertices, and use odd covers
obtained by deleting the constraints at zero (P) and j (Q) respectively. -/
def sameP (i : ℕ) : Bool := decide (i = 0 ∨ 2 ≤ i%4)
def sameQ (n j i : ℕ) : Bool := decide (i%4 = 0 ∨ turn n (n-j) i % 4 = 3)

lemma mass_split (i k : ℕ) (he : i%2 = k%2) :
    wt (sameP i) (decide (i%4 = 0 ∨ k % 4 = 3)) =
      (if i%4 = 1 then 0 else 1) + (if i = 0 then 1 else 0) +
      (if k%4 = 3 then 1 else 0) := by
  simp only [wt,sameP,decide_eq_true_eq]
  split_ifs <;> omega

lemma same_mass (hn : n%4 = 2) (hj : j < n) (hp : 0 < j) (he : j%2 = 0) :
    ∑ i ∈ range n, wt (sameP i) (sameQ n j i) = n := by
  have hei : ∀ i, i%2 = turn n (n-j) i % 2 := by
    intro i; unfold turn; split <;> omega
  have hx : ∀ i, wt (sameP i) (sameQ n j i) =
      (if i%4 = 1 then 0 else 1) + (if i = 0 then 1 else 0) +
      (if turn n (n-j) i % 4 = 3 then 1 else 0) :=
    fun i => mass_split _ _ (hei i)
  simp_rw [hx]
  rw [sum_add_distrib,sum_add_distrib,sum_turn (show n-j < n by omega)
    (fun i => if i%4 = 3 then 1 else 0)]
  have hz : (∑ i ∈ range n, if i = 0 then 1 else 0) = 1 := by
    simp [show 0 < n by omega]
  rw [hz]
  conv_lhs =>
    rw [show n = 4*(n/4)+2 by omega]
  rw [sum_mod4 (fun i => if i = 1 then 0 else 1),
    sum_mod4 (fun i => if i = 3 then 1 else 0)]
  simp
  omega

lemma seesP (hn : n%4 = 2) (hi : i < n) (hne : i ≠ 0) : Saw n sameP i := by
  unfold Saw sameP
  simp only [decide_eq_true_eq]
  unfold left right
  split_ifs <;> omega

set_option maxHeartbeats 500000 in
lemma seesQ (hn : n%4 = 2) (hj : j < n) (hp : 0 < j) (he : j%2 = 0)
    (hi : i < n) (hne : i ≠ j) : Saw n (sameQ n j) i := by
  unfold Saw sameQ
  simp only [decide_eq_true_eq]
  unfold left right turn
  split_ifs <;> omega

lemma same_pattern (hn : n%4 = 2) (h₀ : occ 0) (hj : j < n)
    (hp : 0 < j) (he : j%2 = 0) (hl : occ j) (ha : ∀ i < n, occ i → i%2 = 0) :
    ∃ P Q, Pattern n occ P Q := by
  refine ⟨sameP,sameQ n j,le_of_eq (same_mass hn hj hp he),?_,?_⟩
  · intro i hi hne
    exact ⟨seesP hn hi (fun e => hne (e.symm ▸ h₀)),
      seesQ hn hj hp he hi (fun e => hne (e.symm ▸ hl))⟩
  · intro i hi hoc
    have hev := ha i hi hoc
    constructor
    · simp only [sameP,sameQ,decide_eq_true_eq]
      omega
    · by_cases hz : i = 0
      · exact .inr (seesQ hn hj hp he hi (by omega))
      · exact .inl (seesP hn hi hz)

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
  {C : Ring G} {U : Finset V}

lemma strict_cycle (hG : SeparatedCycles G) (hu : Joined G U) (hs : C.verts ⊆ U)
    (h : Strict G U) : C.n % 4 ≠ 0 := by
  intro he
  obtain ⟨_,_,hp⟩ := period_pattern (occ:=C.occupied U) C.size (.inl he)
  exact pattern_obstruction hG hu hs hp h

lemma strict_occupied (hG : SeparatedCycles G) (hu : Joined G U) (hs : C.verts ⊆ U)
    (h : Strict G U) (h₀ : C.occupied U 0) :
    C.n % 4 = 2 ∧ C.terminal U := by
  have hn : C.n%4 = 2 := by
    have hn' := strict_cycle hG hu hs h
    by_contra hh
    obtain ⟨_,_,hp⟩ := period_pattern C.size (.inr ⟨by omega,h₀⟩)
    exact pattern_obstruction hG hu hs hp h
  have ha : ∀ i < C.n, C.occupied U i → i%2 = 0 := by
    intro i hi hoc
    by_contra hne
    obtain ⟨_,_,hp⟩ := opposite_pattern hn h₀ hi (by omega) hoc
    exact pattern_obstruction hG hu hs hp h
  refine ⟨hn,hs,h₀,?_⟩
  intro i hi hne ho
  obtain ⟨_,_,hp⟩ := same_pattern hn h₀ hi (by omega) (ha i hi ho) ho ha
  exact pattern_obstruction hG hu hs hp h

end Equality
