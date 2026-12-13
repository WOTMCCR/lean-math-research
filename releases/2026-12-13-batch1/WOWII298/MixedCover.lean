module
public import CoverPairs

@[expose] public section

namespace Mixed
open Finset

variable {V : Type*} [DecidableEq V]

lemma count_incidence {X : Finset V} {F : Finset (Finset V)} (h : Valid X F) :
    ∑ x ∈ X, (incidence F x).card = ∑ e ∈ F, e.card := by
  calc
    _ = ∑ x ∈ X, ∑ e ∈ F, if x ∈ e then (1 : ℕ) else 0 := by simp [sum_boole,incidence]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro e he
      rw [sum_boole, filter_mem_eq_inter,inter_eq_right.mpr (h e he).1]
      simp

lemma regular_cover {X : Finset V} {F : Finset (Finset V)}
    (hf : Valid X F) (ih : InductiveBound X)
    (hc : ∀ x ∈ X, price (incidence F x) ≤ 3)
    (ht : ∀ x ∈ X, 3 ≤ ((incidence F x).filter fun e => e.card = 3).card) :
    Solves X F := by
  have reg (x : V) (hx : x ∈ X) :
      (incidence F x).card = 3 ∧ ∀ e ∈ incidence F x, e.card = 3 := by
    have h₁ := card_filter_le (incidence F x) (fun e => e.card = 3)
    have h₂ := ht x hx
    have h₃ := card_le_price (incidence F x)
    have h₄ := hc x hx
    refine ⟨by omega,?_⟩
    have heq : ((incidence F x).filter fun e => e.card = 3) = incidence F x :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    intro e he
    exact (mem_filter.mp (heq.symm ▸ he : e ∈ (incidence F x).filter fun e => e.card = 3)).2
  have tri (e : Finset V) (he : e ∈ F) : e.card = 3 := by
    obtain ⟨hs,hm⟩ := hf e he
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by omega)
    exact (reg x (hs hx)).2 e (mem_filter.mpr ⟨he,hx⟩)
  have hc' := count_incidence hf
  rw [sum_const_nat (fun x hx => (reg x hx).1), sum_const_nat tri] at hc'
  have hw : price F = X.card := by
    unfold price
    rw [sum_const_nat (m:=1) (fun e he => by simp [charge,tri e he])]
    omega
  by_cases h : X.Nonempty
  · obtain ⟨x,hx⟩ := h
    exact pick_variable hf ih x hx (.inr ⟨(reg x hx).1.ge.trans (card_le_price _),hw⟩)
  · have hzero := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
    have hF : F = ∅ := card_eq_zero.mp (by omega)
    exact ⟨∅, by simp [Hits,hF], by simp⟩

theorem mixed_cover (X : Finset V) (F : Finset (Finset V)) (hf : Valid X F) :
    Solves X F := by
  induction X using Finset.strongInductionOn generalizing F with
  | _ X ih =>
    by_cases hc : ∀ x ∈ X, price (incidence F x) ≤ 3
    · by_cases p : ∃ e ∈ F, e.card = 2
      · obtain ⟨e,he,h₂⟩ := p
        obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp h₂
        exact pair_step hf ih hc hne he
      have hlarge (e : Finset V) (he : e ∈ F) : 3 ≤ e.card := by
        have hn : e.card ≠ 2 := fun h => p ⟨e,he,h⟩
        have := (hf e he).2
        omega
      by_cases hr : ∀ x ∈ X, 3 ≤ ((incidence F x).filter fun e => e.card = 3).card
      · exact regular_cover hf ih hc hr
      · push Not at hr
        obtain ⟨x,hx,hm⟩ := hr
        exact forbid_variable hf ih hlarge x hx (by omega)
    · push Not at hc
      obtain ⟨x,hx,hm⟩ := hc
      exact pick_variable hf ih x hx (.inl (by omega))

theorem indexed_cover {ι : Type*} (X : Finset V) (I : Finset ι) (f : ι → Finset V)
    (h : ∀ i ∈ I, f i ⊆ X ∧ 2 ≤ (f i).card) :
    ∃ D : Finset V, (∀ i ∈ I, ∃ x ∈ D, x ∈ f i) ∧
      6*D.card ≤ 2*X.card + ∑ i ∈ I, charge (f i) := by
  have hv : Valid X (I.image f) := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact h i hi
  obtain ⟨D,hd,hc⟩ := mixed_cover _ _ hv
  exact ⟨D, fun i hi => hd _ (mem_image_of_mem _ hi),
    hc.trans (Nat.add_le_add_left (price_image_le I f) _)⟩

end Mixed
