module
public import OMid

@[expose] public section
namespace Gap.Order.Mid
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {d n : ℕ}

lemma IH.strict (ih : IH G d n) (hs : S.card ≤ n) (ht : T ⊆ S)
    (hne : T.Nonempty) {j : V → ℕ} (hv : Valid G j (S \ T)) : val d G j (S \ T) ≤ 0 := by
  have hlt : (S \ T).card < n := by
    rw [card_sdiff_of_subset ht]
    have := card_pos.mpr hne
    have := card_le_card ht
    omega
  exact ih _ _ hlt hv

lemma IH.select (ih : IH G d n) (hd : Range d) (hs : S.card ≤ n) (hv : Valid G k S)
    (ha : A ⊆ T) (ht : T ⊆ S) (hne : T.Nonempty)
    (hx : ∀ v ∈ A, inside G A v + inside G (S \ T) v + 2 ≤ k v)
    {L : ℤ} (hl : bill (wt d) k (S \ T) - bill (wt d) (reduced G k A) (S \ T) ≤ L)
    (hc : bill (wt d) k T + L ≤ price d * ((edgesBetween G T S:ℤ) + edgesBetween G T (S \ T)) +
      pay d * A.card) : val d G k S ≤ 0 := by
  have hr := ih.strict hs ht hne (hv.reduce ha ht)
  have hh := phi_choose hv ha ht hx (wt d) (price d) hd.pay_pos.le
  unfold val at *
  linarith only [hr,hh,hl,hc]

lemma IH.retire (ih : IH G d n) (hd : Range d) (hs : S.card ≤ n) (hv : Valid G k S)
    (hx : x ∈ S) (hk : k x ≤ 1) :
    val d G k S + 2*price d*inside G S x ≤ 0 := by
  have hlt := (card_erase_lt_of_mem hx).trans_le hs
  have hr := ih _ k hlt (hv.mono (erase_subset _ _))
  have hh := mul_nonneg hd.pay_pos.le (sub_nonneg.mpr
    (show (size G k (S.erase x):ℤ) ≤ size G k S by exact_mod_cast size_mono G k (erase_subset x S)))
  unfold val at *
  rw [phi_erase G k _ _ _ hx,low_wt _ _ hk];linarith only [hr, hh]

lemma IH.hide (ih : IH G d n) (hd : Range d) (hs : S.card ≤ n) (hv : Valid G k S)
    (ht : T ⊆ S) (hne : T.Nonempty) (hk : ∀ v ∈ T, k v ≤ 1)
    (he : ∀ v ∈ T, inside G T v = 0) :
    val d G k S + 2*price d*edgesBetween G T S ≤ 0 := by
  have hr := ih.strict hs ht hne (hv.mono sdiff_subset)
  have hh := phi_drop G k (wt d) (price d) hd.pay_pos.le ht
  have ha : bill (wt d) k T = 0 := sum_eq_zero (fun v h => low_wt _ _ (hk v h))
  have hb : arcs G T = 0 := sum_eq_zero he
  have hc := edges_split G ht
  rw [hb,zero_add] at hc
  rw [← hc,ha] at hh
  unfold val at *
  linarith only [hr,hh]

lemma IH.closed (ih : IH G d n) (hd : Range d) (hs : S.card ≤ n)
    (hv : Valid G k S) (hx : x ∈ T) (ht : T ⊆ S) (hk : 2 ≤ k x)
    (hr : inside G (S \ T) x = 0)
    (hc : bill (wt d) k T ≤ price d * ((edgesBetween G T S:ℤ) + edgesBetween G T (S \ T)) + pay d) :
    val d G k S ≤ 0 := by
  have hchange : bill (wt d) k (S \ T) - bill (wt d) (reduced G k {x}) (S \ T) ≤ 0 := by
    have hh := bill_change G k (wt d) {x} (S \ T) 0 (by
      intro y hy
      have ha : ¬ G.Adj x y := inside_zero hr hy
      simp [reduced,inside_single,ha])
    simpa using hh
  apply ih.select hd hs hv (singleton_subset_iff.mpr hx) ht ⟨x,hx⟩ _ hchange
  · simpa only [card_singleton,Nat.cast_one,mul_one,add_zero] using hc
  intro v hv'
  rw [mem_singleton.mp hv',inside_self,hr]
  exact hk

lemma IH.all_high (ih : IH G d n) (hd : Range d) (hs : S.card ≤ n) (hv : Valid G k S)
    (hbad : 0 < val d G k S) : ∀ x ∈ S, 2 ≤ k x := by
  intro x hx
  by_contra! hm
  have := ih.retire hd hs hv hx (by omega)
  have := mul_nonneg (mul_nonneg (by decide : (0:ℤ) ≤ 2) hd.price_pos.le)
    (show 0 ≤ (inside G S x:ℤ) by omega)
  omega

end Gap.Order.Mid
