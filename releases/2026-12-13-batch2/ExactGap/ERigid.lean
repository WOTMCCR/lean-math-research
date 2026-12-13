module
public import ESquare
public import EPath

@[expose] public section
namespace Gap.Order.Three
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {J L : Finset V} {n : ℕ}

set_option maxHeartbeats 700000 in
lemma near_rigid (si : SI G k n) (h : Tight G S 2) (hS : S.card ≤ n) (hv : Valid G k S)
    (hn : 1 < S.card) (hk : ∀ x ∈ S, 3 ≤ k x)
    (hx : x ∈ S) (hy : y ∈ S) (gx : inside G S x = 2) (gy : inside G S y = 2)
    (a : G.Adj x y) (hh : 3 ≤ val G k S) : Rigid G k S := by
  let T := hood G S x ∪ hood G S y
  have ht : T ⊆ S := union_subset (hood_sub _ _ _) (hood_sub _ _ _)
  have h₁ : x ∈ T := mem_union_right _ (in_hood.mpr ⟨hx,a.symm⟩)
  have h₂ : y ∈ T := mem_union_left _ (in_hood.mpr ⟨hy,a⟩)
  have ha : ({x,y}:Finset V) ⊆ T := insert_subset h₁ (singleton_subset_iff.mpr h₂)
  have hcard : T.card ≤ 4 := by
    have hm := card_union_le (hood G S x) (hood G S y)
    rw [hood_card,hood_card,gx,gy] at hm
    exact hm
  have hc (v : V) (hv : v ∈ ({x,y}:Finset V)) : inside G (S \ T) v = 0 := by
    apply inside_absent
    intro z hz b
    obtain ⟨hz₁,hz₂⟩ := mem_sdiff.mp hz
    apply hz₂
    rcases mem_insert.mp hv with hv|hv
    · subst v; exact mem_union_left _ (in_hood.mpr ⟨hz₁,b⟩)
    · rw [mem_singleton.mp hv] at b; exact mem_union_right _ (in_hood.mpr ⟨hz₁,b⟩)
  have hz : ∀ v ∈ ({x,y}:Finset V), inside G {x,y} v + inside G (S \ T) v + 2 ≤ k v := by
    intro v hv'
    have hg := hk v (ht (ha hv'))
    rw [hc v hv']
    rcases mem_insert.mp hv' with hv'|hv'
    · subst v;have := pair_bound G a.ne;omega
    · rw [mem_singleton.mp hv'] at hg ⊢
      rw [pair_comm x y]
      have := pair_bound G a.ne.symm
      omega
  have hb : bill wt k T ≤ (T.card:ℤ)*14 := by
    simpa only [bill,sum_const,nsmul_eq_mul] using
      sum_le_sum (s:=T) (f:=fun v => wt (k v)) (g:=fun _ => (14:ℤ)) (fun v _ => bound_wt (k v))
  have he : 2*T.card ≤ edgesBetween G T S := by
    have ht' := sum_le_sum (s:=T) (f:=fun _ => 2) (g:=inside G S) (fun v hv => h.degree hn (ht hv))
    rw [sum_const,smul_eq_mul,Nat.mul_comm] at ht'
    exact ht'
  have hm : edgesBetween G {x,y} (S \ T) = 0 := sum_eq_zero hc
  have hfee := local_cost (inherited G n) h hS hv ha ht ⟨x,h₁⟩ hz
  rw [hm,card_pair a.ne] at hfee
  have hc4 : T.card = 4 := by omega
  have he8 : edgesBetween G T S = 8 := by omega
  have htd := equal_two h hn ht hc4 he8
  have htk (v : V) (hh' : v ∈ T) : k v = 3 :=
    equal_three h hv hh hk (ht hh') (htd v hh')
  by_cases htS : T = S
  · exact square hh (htS ▸ hc4) htS hx hy a
      (fun v hv => htd v (htS.symm ▸ hv)) (by rwa [← htS])
  have hpr := (ssubset_iff_of_subset ht).mp (Finset.ssubset_iff_subset_ne.mpr ⟨ht,htS⟩)
  have hcut := h.sub ht ⟨x,h₁⟩ hpr
  have hix := inside_split G ht x
  have hiy := inside_split G ht y
  rw [hc x (mem_insert_self _ _),gx] at hix
  rw [hc y (by simp),gy] at hiy
  have hl := sparse_sum (G:=G) hc4 h₁ h₂ a.ne (by omega) (by omega) (by
    intro v h'
    apply inside_pos_iff.mpr
    rcases mem_union.mp h' with h'|h'
    · exact ⟨x,h₁,(in_hood.mp h').2.symm⟩
    · exact ⟨y,h₂,(in_hood.mp h').2.symm⟩)
  have hs := edges_split G ht
  have hp := drop_free (G:=G) (k:=k) ha ht (by
    intro v hv'
    have := hz v hv'
    omega) hm
  rw [card_pair a.ne] at hp
  have hphi := phi_split G k wt 2 18 ht
  change val G k S = val G k (S \ T) + _ - _ - _ - _ at hphi
  have extra := path_impossible si h hS hv ht h₁ (by omega) hc4 (by omega) (by omega) htk (by omega)
  have hrem := cut_bound (inherited G n) h hS
    (show S \ T ⊆ S from sdiff_subset)
    ⟨x,hx,fun hx' => (mem_sdiff.mp hx').2 h₁⟩ (hv.mono sdiff_subset)
  have he' : S \ (S \ T) = T := by
    ext v
    by_cases h' : v ∈ T
    · simp [h',ht h']
    · simp [h']
  rw [he',edges_comm] at hrem
  exfalso;omega

lemma finish_zero (h : Tight G S 2) (hv : Valid G k S) (hn : 1 < S.card)
    (hk : ∀ x ∈ S, 3 ≤ k x)
    (no : ∀ x ∈ S, ∀ y ∈ S, inside G S x = 2 → inside G S y = 2 → ¬ G.Adj x y) :
    val G k S ≤ 0 := by
  let T := S.filter (fun x => inside G S x = 2)
  have hf : Fits G k T := by
    intro x hx
    obtain ⟨hh,he⟩ := mem_filter.mp hx
    have h0 : inside G T x = 0 :=
      inside_absent fun y hy => no x hh y (mem_filter.mp hy).1 he (mem_filter.mp hy).2
    rw [h0]
    have := hk x hh
    omega
  have hp := hf.le_size (show T ⊆ S from filter_subset _ _)
  have hhalf := half hv hk
  have he : 3*S.card ≤ arcs G S + T.card := by
    have hu (v : V) (hv : v ∈ S) :
        3 ≤ inside G S v + (if inside G S v = 2 then 1 else 0) := by
      have := h.degree hn hv
      split <;> omega
    have hh := sum_le_sum hu
    rw [sum_const,smul_eq_mul,Nat.mul_comm,sum_add_distrib,sum_boole,Nat.cast_id] at hh
    exact hh
  have hb : bill wt k S ≤ (S.card:ℤ)*14 := by
    simpa only [bill,sum_const,nsmul_eq_mul] using
      sum_le_sum (s:=S) (f:=fun v => wt (k v)) (g:=fun _ => (14:ℤ)) (fun v _ => bound_wt (k v))
  unfold val phi
  omega

theorem rigid (h : Tight G S 1) (hv : Valid G k S) (hh : 3 ≤ val G k S) :
    Rigid G k S := by
  generalize he : S.card = n
  induction n using Nat.strong_induction_on generalizing S with
  | h n ih =>
    have hi : SI G k n := fun T ht hj h' h'' => ih T.card ht h' hj h'' rfl
    by_cases hn : 1 < S.card
    · by_cases hb : Tight G S 2
      · have hk (x : V) (hx : x ∈ S) : 3 ≤ k x := by
          have := hb.degree hn hx
          have := hv x hx
          have hu : k x ≠ 2 := fun he' => no_mark hi hb he.le hv hn hx he' hh
          omega
        by_contra! bad
        have ht := finish_zero hb hv hn hk (fun _ hx _ hy gx gy a =>
          bad (near_rigid hi hb he.le hv hn hk hx hy gx gy a hh))
        omega
      · unfold Tight at hb
        push Not at hb
        obtain ⟨A,B,hs,hb⟩ := hb
        exact bridge_rigid hi h he.le hv hs (le_antisymm (by omega) (h A B hs)) hh
    · exact small_rigid (by omega) hh

end Gap.Order.Three
