module
public import EAFree

@[expose] public section
namespace Gap.Order.Mid
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {J L : Finset V} {n : ℕ}

variable {d : ℕ}

lemma IH.sharp_labels (ih : IH G d n) (hd : Range d) (hs : S.card ≤ n)
    (hv : Valid G k S) (h6 : 6 ≤ d) (hall : ∀ v ∈ S, 2 ≤ k v) (hbad : allowance d < val d G k S) : ∀ x ∈ S, 3 ≤ k x := by
  intro x hx
  by_contra! hh
  have hx' := hall x hx
  have hk : k x = 2 := by omega
  have hmin := ih.sharp_min hd hs hv h6 hall hbad
  have hg : inside G S x = 2 := by have := hmin x hx;have := hv x hx;omega
  obtain ⟨y,z,hy,hz,a,b,hyz,hu⟩ := two_neigh hg
  obtain ⟨hn,ht,h₀,_,_⟩ := pair_three_info hg a b hyz hu hx
  have he := triple_edges ht hn a b hyz hg
  dsimp only at he
  have h₁ := ih.sharp_no_low hd hs hv h6 hall hbad hx hk hy a
  have h₂ := ih.sharp_no_low hd hs hv h6 hall hbad hx hk hz b
  have hu₁ := ih.sharp_nonfree hd hs hv h6 hall hbad hy
  have hu₂ := ih.sharp_nonfree hd hs hv h6 hall hbad hz
  have hp := sharp_marker hd h6 h₁ h₂ (hv y hy) (hv z hz) hu₁ hu₂
  apply hbad.not_ge
  apply ih.sharp_closed hd hs hv (mem_insert_self _ _) ht hx' h₀
  rw [bill_insert hn,bill_pair hyz,hk,← add_assoc,add_comm _ (pay d)]
  apply hp.trans
  exact add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (by split at he <;> omega) hd.price_pos.le) _) _

lemma slack_bound (hd : Range d) (h6 : 6 ≤ d) (hv : Valid G k S)
    (hall : ∀ v ∈ S, 2 ≤ k v) (hne : S.Nonempty) : val d G k S ≤ allowance d := by
  have ih : IH G d S.card := fun _ _ _ hv' => bound hd hv'
  have hs := le_refl S.card
  by_contra! hbad
  have h₁ := ih.sharp_labels hd hs hv h6 hall hbad
  have h₂ := half hv h₁
  have hm := sum_le_sum (s:=S) (fun v hv' =>
    sharp_cut hd (h₁ v hv') (hv v hv') (ih.sharp_nonfree hd hs hv h6 hall hbad hv'))
  rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum,sum_const,nsmul_eq_mul,mul_comm (S.card:ℤ)] at hm
  have he := mul_le_mul_of_nonneg_left
    (show (S.card:ℤ) ≤ 2*size G k S by exact_mod_cast h₂)
    (show 0 ≤ 9*(d:ℤ) by omega)
  have hl := mul_nonpos_of_nonpos_of_nonneg
    (show allowance d ≤ 0 by unfold allowance;omega)
    (show 0 ≤ (S.card:ℤ)-1 by have := card_pos.mpr hne;omega)
  unfold val phi pay bill arcs at hbad
  linarith only [hm,he,hl,hbad]

end Gap.Order.Mid
