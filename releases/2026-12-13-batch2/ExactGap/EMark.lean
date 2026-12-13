module
public import ELow

@[expose] public section
namespace Gap.Order.Three
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {J L : Finset V} {n : ℕ}

lemma pair_exact (G : SimpleGraph V) [DecidableRel G.Adj] (h : y ≠ z) :
    inside G {y,z} y = if G.Adj y z then 1 else 0 := by
  rw [inside_insert _ (by simpa using h : y ∉ ({z}:Finset V)),
    ite_eq_right (G.loopless.irrefl y),zero_add,inside_single]
  simp [G.adj_comm z y]

lemma triple_cut (ht : ({x,y,z}:Finset V) ⊆ S) (h0 : x ∉ ({y,z}:Finset V))
    (hyz : y ≠ z) (a : G.Adj x y) (b : G.Adj x z) (ha : inside G (S \ {x,y,z}) x = 0) :
    edgesBetween G {x,y,z} (S \ {x,y,z}) + 2 + 2 * (if G.Adj y z then 1 else 0) =
      inside G S y + inside G S z := by
  have h₁ := inside_split G ht y
  have h₂ := inside_split G ht z
  rw [inside_insert _ h0,ite_eq_left a,pair_exact G hyz] at h₁
  have hp : inside G {y,z} z = if G.Adj z y then 1 else 0 := by rw [pair_comm y z,pair_exact G hyz.symm]
  rw [inside_insert _ h0,ite_eq_left b,hp] at h₂
  rw [edges_insert _ h0,edges_pair _ hyz,ha]
  by_cases h : G.Adj y z
  · rw [ite_eq_left h] at h₁ ⊢
    rw [ite_eq_left h.symm] at h₂
    omega
  · rw [ite_eq_right h] at h₁ ⊢
    rw [ite_eq_right (fun e => h e.symm)] at h₂
    omega

lemma replace_mark (si : SI G k n) (h : Tight G S 2) (hS : S.card ≤ n)
    (hv : Valid G k S) (ht : ({x,y,z}:Finset V) ⊆ S)
    (h0 : x ∉ ({y,z}:Finset V)) (hyz : y ≠ z) (a : G.Adj x y) (b : G.Adj x z)
    (ha : inside G (S \ {x,y,z}) x = 0) (hy : 3 ≤ k y) (hz : 3 ≤ k z)
    (hs : inside G S y + inside G S z ≤ 6)
    (hh : 4*((edgesBetween G {x,y,z} (S \ {x,y,z}) / 2 : ℕ):ℤ) ≤ val G k (S \ {x,y,z})) :
    size G k (S \ {x,y,z}) + 2 ≤ size G k S := by
  have hg := triple_cut ht h0 hyz a b ha
  obtain ⟨U,hu,hc,hf,hb,hl⟩ := offer_out si h hS hv ht ⟨x,mem_insert_self _ _⟩ (by omega) hh
  have hm : ({y,z}:Finset V) ⊆ {x,y,z} := subset_insert _ _
  rw [← hc,Nat.add_comm U.card,← card_pair hyz]
  apply union_bound (hm.trans ht) (hu.trans sdiff_subset)
    (Disjoint.mono hm hu disjoint_sdiff_self_right)
  · intro v hv'
    have hhit := edge_at (G:=G) (B:=U) (hm hv')
    have hrel : inside G {y,z} v = if G.Adj y z then 1 else 0 := by
      rcases mem_insert.mp hv' with ht'|ht'
      · subst v;exact pair_exact G hyz
      · rw [mem_singleton.mp ht',pair_comm y z,pair_exact G hyz.symm]
        simp [G.adj_comm z y]
    have hk : 3 ≤ k v := by
      rcases mem_insert.mp hv' with ht'|ht'
      · exact ht'.symm ▸ hy
      rw [mem_singleton.mp ht'];exact hz
    rw [hrel]
    by_cases hyz' : G.Adj y z
    · rw [ite_eq_left hyz'] at hg ⊢;omega
    · rw [ite_eq_right hyz'] at hg ⊢;omega
  · intro v hv'
    have := hf v hv'
    have := inside_mono (G:=G) hm v
    omega

set_option maxHeartbeats 800000 in
lemma no_mark (si : SI G k n) (h : Tight G S 2) (hS : S.card ≤ n) (hv : Valid G k S)
    (hn : 1 < S.card) (hx : x ∈ S) (hk : k x = 2) (hh : 3 ≤ val G k S) : False := by
  have ih := inherited G n
  have hd : inside G S x = 2 := by
    have := h.degree hn hx
    have := hv x hx
    omega
  obtain ⟨y,z,hy,hz,a,b,hyz,hu⟩ := two_neigh hd
  obtain ⟨h0,ht,ha,he,_⟩ := pair_three_info hd a b hyz hu hx
  have hyt := h.degree hn hy
  have hzt := h.degree hn hz
  have hyk := hv y hy
  have hzk := hv z hz
  have hne : ({x,y,z}:Finset V).Nonempty := ⟨x,mem_insert_self _ _⟩
  have he₂ : wt (k x) = 9 := by rw [hk];rfl
  have hw₁ := bound_wt (k y)
  have hw₂ := bound_wt (k z)
  have hu₁ : ({x}:Finset V) ⊆ {x,y,z} := by simp
  have hf : ∀ w ∈ ({x}:Finset V), inside G {x} w + inside G (S \ {x,y,z}) w + 2 ≤ k w := by
    intro w hw
    rw [mem_singleton.mp hw,inside_self,ha,hk]
  have hB := local_cost ih h hS hv hu₁ ht hne hf
  rw [bill_insert h0,bill_pair hyz,edges_single,ha,card_singleton,he] at hB
  have hm (v : V) (hh : k v = 2) : wt (k v) = 9 := by rw [hh];rfl
  have u₁ := hm y
  have u₂ := hm z
  have hky : 3 ≤ k y := by omega
  have hkz : 3 ≤ k z := by omega
  by_cases ht' : inside G S y = 2 ∧ inside G S z = 2
  · have hh' := two_cross ht h0 a b
    have hd' : ({y,z}:Finset V) ⊆ {x,y,z} := subset_insert _ _
    have he' := local_cost ih h hS hv hd' ht hne (by
      intro w hw
      rcases mem_insert.mp hw with hw|hw
      · subst w;omega
      · rw [mem_singleton.mp hw];omega)
    rw [bill_insert h0,bill_pair hyz,edges_pair _ hyz,card_pair hyz,he] at he'
    omega
  have hco := phi_split G k wt 2 18 ht
  rw [bill_insert h0,bill_pair hyz,he] at hco
  change val G k S = val G k (S \ {x,y,z}) + _ - _ - _ - _ at hco
  have hp := drop_free (G:=G) (k:=k) hu₁ ht (by
    intro v hv'
    rw [mem_singleton.mp hv',inside_self,hk]) (by rw [edges_single,ha])
  rw [card_singleton] at hp
  have hg := triple_cut ht h0 hyz a b ha
  have hx' := replace_mark si h hS hv ht h0 hyz a b ha hky hkz (by omega) (by omega)
  have hm' := cut_bound ih h hS
    (show S \ {x,y,z} ⊆ S from sdiff_subset)
    ⟨x,hx,fun hr => (mem_sdiff.mp hr).2 (mem_insert_self _ _)⟩ (hv.mono sdiff_subset)
  have he' : S \ (S \ {x,y,z}) = {x,y,z} := by
    ext v
    by_cases h₁ : v ∈ ({x,y,z}:Finset V)
    · simp [h₁,ht h₁]
    · simp [h₁]
  rw [he',edges_comm] at hm'
  omega

end Gap.Order.Three
