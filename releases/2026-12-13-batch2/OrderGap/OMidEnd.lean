module
public import OBi

@[expose] public section
namespace Gap.Order.Mid
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {n : ℕ}

lemma IH.finish (ih : IH G 4 n) (hs : S.card ≤ n) (hv : Valid G k S) :
    val 4 G k S ≤ 0 := by
  by_contra! hb
  obtain ⟨x,hc⟩ := ih.center hs hv hb
  obtain ⟨A,T,R,st⟩ := hc.star
  have hd : Range 4 := ⟨by decide,by decide⟩
  have hall := ih.labels hd hs hv hb
  let F := fringe G k A R
  obtain ⟨hf,h₁,h₂⟩ := st.fringe_data hall
  change ∀ v ∈ F, k v = 4 ∧ inside G A v = 3 at hf
  change 3*F.card ≤ edgesBetween G A R at h₁
  change edgesBetween G A F = 3*F.card at h₂
  have hT : 0 < T.card := by have := card_le_card st.part;have := st.card;omega
  have hr : R.card < n := by
    rw [st.rest,card_sdiff_of_subset st.sub]
    have := card_le_card st.sub
    omega
  have hvr : Valid G (reduced G k A) R := by rw [st.rest]; exact hv.reduce st.part st.sub
  have hh := ih R _ hr hvr
  have he : A.card + size G (reduced G k A) R ≤ size G k S := by
    rw [st.rest]
    apply choose_extend hv st.part st.sub
    rw [← st.rest]
    exact st.safe
  rw [st.card] at he
  have hm := st.count
  have hcost := st.cost
  change val 4 G k S ≤ val 4 G (reduced G k A) R + 208 -
      5*(12+(edgesBetween G A R:ℤ)) + 14*edgesBetween G A R + 10*F.card -
      72*((size G k S:ℤ) - size G (reduced G k A) R) at hcost
  have hF : F.card = 2 := by omega
  have ha : arcs G A = 0 := by omega
  have hg : edgesBetween G A F = edgesBetween G A R := by omega
  have hi (v : V) (hm' : v ∈ F) : inside G R v = 0 := by
    have hk : reduced G k A v ≤ 1 := by rw [reduced,(hf v hm').1,(hf v hm').2]
    have hi' := ih.retire hd hr.le hvr (in_fringe.mp hm').1 hk
    have hpr : price 4 = 5 := by decide
    rw [hpr] at hi'
    omega
  have hu := st.rebuild (show F ⊆ R from filter_subset _ _) hF ha hg hf hi
  omega

theorem bound {d : ℕ} (hd : Range d) (hv : Valid G k S) : val d G k S ≤ 0 := by
  generalize he : S.card = n
  induction n using Nat.strong_induction_on generalizing S k with
  | h n ih =>
    have hi : IH G d n := fun T j ht hj => ih T.card ht hj rfl
    by_contra! hb
    have he' := hi.cap_four hd he.le hv hb
    subst d
    exact hb.not_ge (hi.finish he.le hv)

end Gap.Order.Mid
