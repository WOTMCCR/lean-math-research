module
public import EMark

@[expose] public section
namespace Gap.Order.Three
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {J L : Finset V} {n : ℕ}

lemma path_impossible (si : SI G k n) (h : Tight G S 2) (hS : S.card ≤ n)
    (hv : Valid G k S) (ht : T ⊆ S) (hx : x ∈ T) (hx' : inside G T x = 2)
    (hc : T.card = 4) (he : arcs G T = 6) (hed : edgesBetween G T (S \ T) = 2)
    (hk : ∀ v ∈ T, k v = 3) (hp : 3 ≤ val G k (S \ T)) :
    size G k (S \ T) + 3 ≤ size G k S := by
  have hn : ∃ v ∈ S, v ∉ S \ T := ⟨x,ht hx,fun hx' => (mem_sdiff.mp hx').2 hx⟩
  have hlt := card_lt_card ((ssubset_iff_of_subset (show S \ T ⊆ S from sdiff_subset)).mpr hn)
  have he' : S \ (S \ T) = T := by
    ext v
    by_cases h₁ : v ∈ T
    · simp [h₁,ht h₁]
    · simp [h₁]
  have hR : edgesBetween G (S \ T) (S \ (S \ T)) = 2 := by rw [he',edges_comm,hed]
  have hr := low_cut h (show S \ T ⊆ S from sdiff_subset) hn (by omega)
  have hu := si (S \ T) (hlt.trans_le hS) (hv.mono sdiff_subset) hr hp
  obtain ⟨U,hU,cU,fU,eU⟩ := hu.robust T disjoint_sdiff_self_left (by rw [edges_comm,hed];omega)
  rw [edges_comm G (S \ T) T,hed] at eU
  have hz : edgesBetween G U T = 0 := by omega
  have hf : Fits G k (T.erase x) := by
    intro v hv'
    have ha := arcs_erase G hx
    have hb := arcs_erase G hv'
    rw [hk v (mem_of_mem_erase hv')]
    omega
  have hf' : Fits G k U := by
    intro v hv'
    have := fU v hv'
    omega
  have := union_free (hU.trans sdiff_subset) ((erase_subset x T).trans ht)
    (Disjoint.mono hU (erase_subset _ _) disjoint_sdiff_self_left) hf' hf
    (fun v hv' w hw => no_cut hz v hv' w (mem_of_mem_erase hw))
  rw [cU,card_erase_of_mem hx,hc] at this
  exact this

lemma sparse_sum (hT : T.card = 4) (hx : x ∈ T) (hy : y ∈ T) (hne : x ≠ y)
    (gx : inside G T x = 2) (gy : inside G T y = 2)
    (h : ∀ v ∈ T, 1 ≤ inside G T v) : 6 ≤ arcs G T := by
  have hu (v : V) (hv : v ∈ T) :
      1 + (if v ∈ ({x,y}:Finset V) then 1 else 0) ≤ inside G T v := by
    split
    · rename_i hm
      rcases mem_insert.mp hm with hm|hm
      · subst v;omega
      · rw [mem_singleton.mp hm];omega
    · exact h v hv
  have hh := sum_le_sum hu
  have hs : ({x,y}:Finset V) ⊆ T := insert_subset hx (singleton_subset_iff.mpr hy)
  rw [sum_add_distrib,sum_const,smul_eq_mul,hT,sum_boole,Nat.cast_id,filter_mem_eq_inter,
    inter_eq_right.mpr hs,card_pair hne] at hh
  exact hh

lemma equal_two (h : Tight G S 2) (hn : 1 < S.card) (ht : T ⊆ S)
    (hc : T.card = 4) (he : edgesBetween G T S = 8) :
    ∀ v ∈ T, inside G S v = 2 := by
  intro v hv
  have hs := sum_le_sum (s:=T.erase v) (f:=fun _ => 2) (g:=inside G S)
    (fun _ hu => h.degree hn (ht (mem_of_mem_erase hu)))
  rw [sum_const,smul_eq_mul,card_erase_of_mem hv,hc] at hs
  have := add_sum_erase T (inside G S) hv
  have := h.degree hn (ht hv)
  unfold edgesBetween at he
  omega

lemma equal_three (h : Tight G S 2) (hv : Valid G k S) (hh : 3 ≤ val G k S)
    (hk : ∀ v ∈ S, 3 ≤ k v) (hx : x ∈ S) (hd : inside G S x = 2) : k x = 3 := by
  by_contra! hb
  have ht := singleton_subset_iff.mpr hx
  have h' := hk x hx
  have he := local_cost (inherited G S.card) h le_rfl hv (Subset.refl {x}) ht
    (singleton_nonempty _) (by
      intro v hv'
      rw [mem_singleton.mp hv',inside_self]
      have := inside_mono (G:=G) (show S \ {x} ⊆ S from sdiff_subset) x
      omega)
  rw [edges_single,edges_single,hd,card_singleton,show bill wt k {x} = wt (k x) by simp [bill]] at he
  have := inside_mono (G:=G) (show S \ {x} ⊆ S from sdiff_subset) x
  have := bound_wt (k x)
  omega

end Gap.Order.Three
