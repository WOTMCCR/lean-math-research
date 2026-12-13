module
public import OMidEnd

@[expose] public section
namespace Gap.Order.Mid
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {J L : Finset V} {n : ℕ}

variable {d : ℕ}

def allowance (d : ℕ) : ℤ := 9 - 2*(d:ℤ)

lemma sharp_budget (hd : Range d) (h6 : 6 ≤ d) :
    top d ≤ pay d + allowance d ∧
    wt d 2 + top d ≤ pay d + 2*price d + allowance d ∧
    2*wt d 2 + top d ≤ pay d + 6*price d + allowance d := by
  rw [wt_two hd]
  obtain rfl|rfl|rfl : d=6 ∨ d=7 ∨ d=8 := by have := hd.hi;omega
  all_goals decide

lemma sharp_free (hd : Range d) {D r : ℕ} (hk : D ≤ r) :
    wt d r + rate d * D ≤ pay d + 2 * price d * D + allowance d := by
  rcases hd.cases with rfl|rfl|rfl|rfl|rfl <;> unfold wt rate pay price allowance <;> split_ifs <;> omega

set_option maxHeartbeats 600000 in
lemma sharp_marker (hd : Range d) (h6 : 6 ≤ d) {u v x y : ℕ} (hx : 3 ≤ u) (hy : 3 ≤ v)
    (hx' : x ≤ u) (hy' : y ≤ v) (hu : u ≤ x+1) (hv : v ≤ y+1) :
    wt d 2 + wt d u + wt d v ≤ pay d + price d * (2*((x:ℤ)+y)-2) + allowance d := by
  rw [wt_two hd]
  rcases hd.cases with rfl|rfl|rfl|rfl|rfl <;> unfold wt pay price allowance <;> split_ifs <;> omega

lemma sharp_cut (hd : Range d) {r D : ℕ} (hi : 3 ≤ r) (hD : D ≤ r) (hn : r ≤ D+1) :
    wt d r - price d * D ≤ 9*(d:ℤ) + allowance d := by
  rcases hd.cases with rfl|rfl|rfl|rfl|rfl <;> unfold wt price allowance <;> split_ifs <;> omega

lemma IH.sharp_select (ih : IH G d n) (hd : Range d) (hs : S.card ≤ n) (hv : Valid G k S)
    (ha : A ⊆ T) (ht : T ⊆ S) (hne : T.Nonempty)
    (hx : ∀ v ∈ A, inside G A v + inside G (S \ T) v + 2 ≤ k v)
    {L : ℤ} (hl : bill (wt d) k (S \ T) - bill (wt d) (reduced G k A) (S \ T) ≤ L)
    (hc : bill (wt d) k T + L ≤ price d * ((edgesBetween G T S:ℤ) + edgesBetween G T (S \ T)) +
      pay d * A.card + allowance d) : val d G k S ≤ allowance d := by
  have hr := ih.strict hs ht hne (hv.reduce ha ht)
  have hh := phi_choose hv ha ht hx (wt d) (price d) hd.pay_pos.le
  unfold val at *
  linarith only [hr,hh,hl,hc]

lemma IH.sharp_closed (ih : IH G d n) (hd : Range d) (hs : S.card ≤ n)
    (hv : Valid G k S) (hx : x ∈ T) (ht : T ⊆ S) (hk : 2 ≤ k x)
    (hr : inside G (S \ T) x = 0)
    (hc : bill (wt d) k T ≤ price d * ((edgesBetween G T S:ℤ) + edgesBetween G T (S \ T)) + pay d + allowance d) :
    val d G k S ≤ allowance d := by
  have hchange : bill (wt d) k (S \ T) - bill (wt d) (reduced G k {x}) (S \ T) ≤ 0 := by
    have hh := bill_change G k (wt d) {x} (S \ T) 0 (by
      intro y hy
      have ha : ¬ G.Adj x y := inside_zero hr hy
      simp [reduced,inside_single,ha])
    simpa using hh
  apply ih.sharp_select hd hs hv (singleton_subset_iff.mpr hx) ht ⟨x,hx⟩ _ hchange
  · simpa only [card_singleton,Nat.cast_one,mul_one,add_zero] using hc
  intro v hv'
  rw [mem_singleton.mp hv',inside_self,hr]
  exact hk

end Gap.Order.Mid
