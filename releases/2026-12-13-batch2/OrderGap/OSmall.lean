module
public import OMidGate

@[expose] public section
namespace Gap.Order.Mid
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {d n : ℕ}

lemma IH.min_degree (ih : IH G d n) (hd : Range d) (hs : S.card ≤ n) (hv : Valid G k S)
    (hbad : 0 < val d G k S) : ∀ x ∈ S, 2 ≤ inside G S x := by
  have hall := ih.all_high hd hs hv hbad
  intro x hx
  have hk := hall x hx
  have hsub : ({x}:Finset V) ⊆ S := singleton_subset_iff.mpr hx
  have hh : bill (wt d) k {x} = wt d (k x) := by simp [bill]
  have he := inside_split G hsub x
  rw [inside_self, Nat.zero_add] at he
  have hw := max_wt hd (k x)
  obtain ⟨h₁,_,h₂,_⟩ := budget hd
  have hm := hd.price_pos
  by_contra! hg
  apply hbad.not_ge
  by_cases h0 : inside G S x = 0
  · apply ih.closed hd hs hv (mem_singleton_self _) hsub hk (he.trans h0)
    rw [hh,edges_single,edges_single,he,h0]
    simpa using hw.trans h₁
  have h1 : inside G S x = 1 := by omega
  by_cases hk' : k x = 2
  · obtain ⟨y,hy,a⟩ := inside_pos_iff.mp (show 0 < inside G S x by omega)
    have ht : ({x,y}:Finset V) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
    have hu : inside G (S \ {x,y}) x = 0 := by
      apply inside_absent
      intro z hz b
      have hzy := Three.one_unique h1 hy a (mem_sdiff.mp hz).1 b
      exact (mem_sdiff.mp hz).2 (by simp [hzy])
    apply ih.closed hd hs hv (mem_insert_self _ _) ht hk hu
    rw [bill_pair a.ne,hk',edges_pair _ a.ne S]
    have hy' : 0 < inside G S y := inside_pos_iff.mpr ⟨x,hx,a.symm⟩
    have h₃ := mul_le_mul_of_nonneg_left
      (show (2:ℤ) ≤ ↑(inside G S x + inside G S y) + (edgesBetween G {x,y} (S \ {x,y}):ℤ) by omega)
      hm.le
    linarith only [h₃,h₂,max_wt hd (k y)]
  · have hl := bill_change G k (wt d) {x} (S \ {x}) (36-3*(d:ℤ)) (by
      intro v _; exact loss_crude hd _ _)
    apply ih.select hd hs hv (Subset.refl _) hsub ⟨x,mem_singleton_self _⟩ _ hl
    · rw [hh,edges_single,edges_single,he,h1,card_singleton]
      rw [wt_two hd] at h₂
      push_cast
      linarith only [hw,h₂]
    intro y hy
    rw [mem_singleton.mp hy,inside_self,he,h1]
    omega

lemma triple_edges (ht : ({x,y,z}:Finset V) ⊆ S) (hn : x ∉ ({y,z}:Finset V))
    (a : G.Adj x y) (b : G.Adj x z) (hyz : y ≠ z) (hx : inside G S x = 2) :
    let T : Finset V := {x,y,z}
    edgesBetween G T S + edgesBetween G T (S \ T) + 2*(if G.Adj y z then 1 else 0) =
      2*(inside G S y + inside G S z) := by
  have ha : arcs G {x,y,z} = 4 + 2*(if G.Adj y z then 1 else 0) := by
    rw [arcs_insert _ hn, arcs_insert _ (show y ∉ ({z}:Finset V) by simpa using hyz)]
    have h₁ : inside G {y,z} x = 2 := by
      rw [inside_of_all,card_pair hyz]
      intro v hv; rcases mem_insert.mp hv with h|h
      · exact h ▸ a
      · rw [mem_singleton.mp h];exact b
    have h₂ : arcs G {z} = 0 := by simp only [arcs,sum_singleton,inside_self]
    rw [h₁,h₂,inside_single]
    simp only [G.adj_comm z y]
    omega
  have he := edges_split G ht
  rw [ha] at he
  have htotal : edgesBetween G {x,y,z} S = 2 + (inside G S y + inside G S z) := by
    rw [edges_insert _ hn,edges_pair _ hyz,hx]
  dsimp only
  omega

lemma IH.no_low_adj (ih : IH G d n) (hd : Range d) (hs : S.card ≤ n) (hv : Valid G k S)
    (hbad : 0 < val d G k S) (hx : x ∈ S) (hk : k x = 2) (hy : y ∈ S) (a : G.Adj x y) :
    3 ≤ k y := by
  have hmin := ih.min_degree hd hs hv hbad
  have hall := ih.all_high hd hs hv hbad
  have hdx : inside G S x = 2 := by have := hv x hx;have := hmin x hx;omega
  obtain ⟨u,z,hu,hz,b,c,huz,he⟩ := two_neigh hdx
  obtain ⟨hn,ht,h₀,hed,_⟩ := pair_three_info hdx b c huz he hx
  have hm : y ∈ ({u,z}:Finset V) := he ▸ (in_hood.mpr ⟨hy,a⟩)
  by_contra! hh
  have h₂ : k y = 2 := by have := hall y hy;omega
  have hw : wt d (k u) + wt d (k z) ≤ wt d 2 + top d := by
    rcases mem_insert.mp hm with h'|h'
    · rw [← h',h₂];exact add_le_add_right (max_wt hd (k z)) _
    · rw [← mem_singleton.mp h',h₂,add_comm]
      exact add_le_add_right (max_wt hd (k u)) _
  apply hbad.not_ge
  apply ih.closed hd hs hv (mem_insert_self _ _) ht (hall x hx) h₀
  rw [bill_insert hn,bill_pair huz,hk]
  have h₃ := mul_le_mul_of_nonneg_left
    (show (6:ℤ) ≤ ↑(edgesBetween G {x,u,z} S) + (edgesBetween G {x,u,z} (S \ {x,u,z}):ℤ) by
      have := hmin u hu;have := hmin z hz;omega) hd.price_pos.le
  linarith only [hw,h₃,(budget hd).2.2.2]

end Gap.Order.Mid
