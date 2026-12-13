module
public import OFree

@[expose] public section
namespace Gap.Order.Mid
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {d n : ℕ}

lemma IH.triangle (ih : IH G 4 n) (hs : S.card ≤ n) (hv : Valid G k S)
    (ht : ({x,y,z}:Finset V) ⊆ S) (hn : x ∉ ({y,z}:Finset V))
    (a : G.Adj x y) (b : G.Adj x z) (c : G.Adj y z)
    (hx : inside G S x = 2) (hk : k x = 2)
    (hy : inside G S y + 1 = k y) (hz : inside G S z + 1 = k z)
    (h₁ : inside G S y ≤ 3) (h₂ : inside G S z ≤ 3)
    (h₃ : 2 ≤ inside G S y) (h₄ : 2 ≤ inside G S z) :
    val 4 G k S ≤ 0 := by
  have hd : Range 4 := ⟨by decide,by decide⟩
  have hh := Three.two_cross ht hn a b
  have hn' : ({y,z}:Finset V) ⊆ {x,y,z} := subset_insert _ _
  let R := S \ {x,y,z}
  have hl := bill_change G k (wt 4) {y,z} R (36-3*((4:ℕ):ℤ)) (by
    intro v _;exact loss_crude hd _ _)
  apply ih.select hd hs hv hn' ht ⟨x,mem_insert_self _ _⟩ _ hl
  · have hy' : 0 < inside G {y,z} y := inside_pos_iff.mpr ⟨z,by simp,c⟩
    have hz' : 0 < inside G {y,z} z := inside_pos_iff.mpr ⟨y,by simp,c.symm⟩
    have hw₁ := max_wt hd (k y)
    have hw₂ := max_wt hd (k z)
    rw [bill_insert hn,bill_pair c.ne,hk,wt_two hd,edges_insert G hn,edges_insert G hn,
      edges_pair G c.ne,edges_pair G c.ne,card_pair c.ne]
    unfold R
    unfold top price pay at *
    omega
  intro v hm
  rcases mem_insert.mp hm with hm|hm
  · subst v;omega
  · rw [mem_singleton.mp hm];omega

lemma IH.labels (ih : IH G d n) (hd : Range d) (hs : S.card ≤ n)
    (hv : Valid G k S) (hbad : 0 < val d G k S) : ∀ x ∈ S, 3 ≤ k x := by
  intro x hx
  by_contra! hh
  have hx' := ih.all_high hd hs hv hbad x hx
  have hk : k x = 2 := by omega
  have hmin := ih.min_degree hd hs hv hbad
  have hg : inside G S x = 2 := by have := hmin x hx;have := hv x hx;omega
  obtain ⟨y,z,hy,hz,a,b,hyz,hu⟩ := two_neigh hg
  obtain ⟨hn,ht,h₀,_,_⟩ := pair_three_info hg a b hyz hu hx
  have he := triple_edges ht hn a b hyz hg
  dsimp only at he
  have h₁ := ih.no_low_adj hd hs hv hbad hx hk hy a
  have h₂ := ih.no_low_adj hd hs hv hbad hx hk hz b
  have hu₁ := ih.nonfree hd hs hv hbad hy
  have hu₂ := ih.nonfree hd hs hv hbad hz
  have hp := marker_cost hd h₁ h₂ (hv y hy) (hv z hz) hu₁ hu₂
  apply hbad.not_ge
  have hh' : (wt d 2 + wt d (k y) + wt d (k z) ≤
      price d * ((edgesBetween G {x,y,z} S:ℤ)+edgesBetween G {x,y,z} (S \ {x,y,z})) + pay d) →
      val d G k S ≤ 0 := by
    intro hc
    apply ih.closed hd hs hv (mem_insert_self _ _) ht hx' h₀
    rw [bill_insert hn,bill_pair hyz,hk,← add_assoc];exact hc
  rcases hp with hle|⟨hd',h₃,h₄,h₅,h₆,hle⟩
  · apply hh'
    rw [add_comm _ (pay d)]
    refine hle.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hd.price_pos.le) _)
    split at he <;> omega
  · by_cases c : G.Adj y z
    · subst d
      exact ih.triangle hs hv ht hn a b c hg hk h₃ h₄ h₅ h₆ (hmin y hy) (hmin z hz)
    apply hh'
    rw [ite_eq_right c] at he
    rw [add_comm _ (pay d)]
    refine hle.trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hd.price_pos.le) _)
    omega

omit [DecidableEq V] in
lemma cut_finish {S : Finset V} (hp : S.card ≤ 2 * size G k S)
    (h : bill (wt d) k S - price d * arcs G S ≤ 9*(d:ℤ)*S.card) :
    val d G k S ≤ 0 := by
  have h₁ := mul_le_mul_of_nonneg_left
    (show (S.card:ℤ) ≤ 2*size G k S by exact_mod_cast hp)
    (show 0 ≤ 9*(d:ℤ) by omega)
  unfold val phi pay
  linarith only [h,h₁]

lemma IH.cap_four (ih : IH G d n) (hd : Range d) (hs : S.card ≤ n)
    (hv : Valid G k S) (hbad : 0 < val d G k S) : d = 4 := by
  by_contra hn
  apply hbad.not_ge
  have h₁ := ih.labels hd hs hv hbad
  apply cut_finish (half hv h₁)
  have hm := sum_le_sum (s:=S) (fun v hv' =>
    cut_cost hd (h₁ v hv') (hv v hv') (ih.nonfree hd hs hv hbad hv') hn)
  rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum,sum_const,nsmul_eq_mul,mul_comm (S.card:ℤ)] at hm
  exact hm

end Gap.Order.Mid
