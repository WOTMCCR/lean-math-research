module
public import EALow

@[expose] public section
namespace Gap.Order.Mid
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {J L : Finset V} {n : ℕ}

variable {d : ℕ}

lemma IH.sharp_credit (ih : IH G d n) (hd : Range d) (hs : S.card ≤ n)
    (hv : Valid G k S) (h6 : 6 ≤ d) (hall : ∀ v ∈ S, 2 ≤ k v) (hbad : allowance d < val d G k S) (hx : x ∈ S) :
    let R := S \ {x}
    let T := fringe G k {x} R
    val d G (reduced G k {x}) R + 2*price d*T.card ≤ 0 := by
  let R := S \ {x}
  let T := fringe G k {x} R
  have hu := singleton_subset_iff.mpr hx
  have hr : R.card < n := by
    have := card_pos.mpr (show S.Nonempty from ⟨x,hx⟩)
    dsimp [R];rw [card_sdiff_of_subset hu,card_singleton];omega
  have hj := hv.reduce (Subset.refl _) hu
  change val d G (reduced G k {x}) R + 2*price d*T.card ≤ 0
  by_cases he : T = ∅
  · rw [he,card_empty,Nat.cast_zero,mul_zero,add_zero];exact ih R _ hr hj
  have ht : T ⊆ R := filter_subset _ _
  have hs' : R ⊆ S := sdiff_subset
  have hh (v : V) (hm : v ∈ T) : k v = 2 := by
    have h₁ := (in_fringe.mp hm).2
    have h₂ := hall v (hs' (ht hm))
    have h₃ := inside_le_card G {x} v
    rw [card_singleton] at h₃
    omega
  have hbound : T.card ≤ edgesBetween G T R := by
    have hm (v : V) (h₁ : v ∈ T) : 1 ≤ inside G R v := by
      have := ih.sharp_min hd hs hv h6 hall hbad v (hs' (ht h₁))
      have := inside_split G hu v
      have h₃ := inside_le_card G {x} v
      rw [card_singleton] at h₃
      unfold R
      omega
    have hh' := sum_le_sum hm
    simpa only [sum_const,smul_eq_mul,mul_one,edgesBetween] using hh'
  have hh₁ : ∀ v ∈ T, reduced G k {x} v ≤ 1 := by
    intro v h₁
    have := (in_fringe.mp h₁).2
    unfold reduced
    omega
  have hh₂ : ∀ v ∈ T, inside G T v = 0 := by
    intro v h₁
    apply inside_absent
    intro y hy a
    have := ih.sharp_no_low hd hs hv h6 hall hbad (hs' (ht h₁)) (hh v h₁) (hs' (ht hy)) a
    have := hh y hy
    omega
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hbound)
    (mul_nonneg (by decide : (0:ℤ) ≤ 2) hd.price_pos.le)) _).trans
      (ih.hide hd hr.le hj ht (nonempty_iff_ne_empty.mpr he) hh₁ hh₂)

lemma IH.sharp_nonfree (ih : IH G d n) (hd : Range d) (hs : S.card ≤ n)
    (hv : Valid G k S) (h6 : 6 ≤ d) (hall : ∀ v ∈ S, 2 ≤ k v) (hbad : allowance d < val d G k S) (hx : x ∈ S) :
    k x ≤ inside G S x + 1 := by
  by_contra! hk
  let R := S \ {x}
  have ht := singleton_subset_iff.mpr hx
  have h₀ := inside_split G ht x
  rw [inside_self,Nat.zero_add] at h₀
  have he : ∀ v ∈ ({x}:Finset V), inside G {x} v + inside G R v + 2 ≤ k v := by
    intro v hv'
    rw [mem_singleton.mp hv',inside_self]
    unfold R
    omega
  have hh := phi_choose hv (Subset.refl _) ht he (wt d) (price d) hd.pay_pos.le
  have hi := ih.sharp_credit hd hs hv h6 hall hbad hx
  have hl := loss_total hd G k {x} R
  have hb := sharp_free hd (hv x hx)
  have h₁ : bill (wt d) k {x} = wt d (k x) := by simp [bill]
  dsimp only at hi
  unfold val at hi hbad
  unfold R at hl
  rw [edges_single,h₀] at hl
  rw [h₁,edges_single,edges_single,h₀,card_singleton,Nat.cast_one,mul_one] at hh
  linarith only [hh,hi,hl,hb,hbad]

end Gap.Order.Mid

