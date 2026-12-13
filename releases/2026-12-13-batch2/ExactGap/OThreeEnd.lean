module
public import OMarker

@[expose] public section
namespace Gap.Order.Three
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {n : ℕ}

lemma near (ih : IH G n) (h : Tight G S 2) (hS : S.card ≤ n) (hv : Valid G k S)
    (hn : 1 < S.card) (hk : ∀ x ∈ S, 3 ≤ k x)
    (hx : x ∈ S) (hy : y ∈ S) (gx : inside G S x = 2) (gy : inside G S y = 2)
    (a : G.Adj x y) : val G k S ≤ 4 := by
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
  apply gate ih h hS hv ha ht ⟨x,h₁⟩
  · intro v hh
    have hg := hk v (ht (ha hh))
    rw [hc v hh]
    rcases mem_insert.mp hh with hh|hh
    · subst v;have := pair_bound G a.ne;omega
    · rw [mem_singleton.mp hh] at hg ⊢
      rw [pair_comm x y]
      have := pair_bound G a.ne.symm
      omega
  · have hb : bill wt k T ≤ (T.card:ℤ)*14 := by
      simpa only [bill,sum_const,nsmul_eq_mul] using
        sum_le_sum (s:=T) (f:=fun v => wt (k v)) (g:=fun _ => (14:ℤ)) (fun v _ => bound_wt (k v))
    have he : 2*T.card ≤ edgesBetween G T S := by
      have ht' := sum_le_sum (s:=T) (f:=fun _ => 2) (g:=inside G S) (fun v hv => h.degree hn (ht hv))
      rw [sum_const,smul_eq_mul,Nat.mul_comm] at ht'
      exact ht'
    have hm : edgesBetween G {x,y} (S \ T) = 0 := sum_eq_zero hc
    rw [hm,card_pair a.ne]
    omega

lemma final_bound (h : Tight G S 2) (hv : Valid G k S) (hn : 1 < S.card)
    (hk : ∀ x ∈ S, 3 ≤ k x)
    (no : ∀ x ∈ S, ∀ y ∈ S, inside G S x = 2 → inside G S y = 2 → ¬ G.Adj x y) :
    val G k S ≤ 4 := by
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

lemma small (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (hs : S.card ≤ 1) :
    val G k S ≤ 4 := by
  by_cases h0 : S = ∅
  · subst S;unfold val;rw [phi_empty];omega
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show S.card = 1 by have := card_pos.mpr (nonempty_iff_ne_empty.mpr h0);omega)
  have hh : bill wt k {x} = wt (k x) := by simp [bill]
  unfold val phi
  by_cases hk : 2 ≤ k x
  · have hf : Fits G k {x} := by
      intro y hy
      rw [mem_singleton.mp hy,inside_self]; exact hk
    have := hf.le_size (Subset.refl _)
    have := card_singleton x
    have := bound_wt (k x)
    omega
  · have hw : wt (k x) = 4 := ite_eq_left (by omega)
    omega

theorem bound (h : Tight G S 1) (hv : Valid G k S) : val G k S ≤ 4 := by
  generalize he : S.card = n
  induction n using Nat.strong_induction_on generalizing S k with
  | h n ih =>
    have hi : IH G n := fun T j ht hj hh => ih T.card ht hh hj rfl
    by_cases hn : 1 < S.card
    · by_cases hb : Tight G S 2
      · by_cases he' : ∃ x ∈ S, k x = 2
        · obtain ⟨x,hx,hk⟩ := he'
          exact marker hi hb he.le hv hn hx hk
        have hk (x : V) (hx : x ∈ S) : 3 ≤ k x := by
          have := hb.degree hn hx
          have := hv x hx
          have hu : k x ≠ 2 := fun he => he' ⟨x,hx,he⟩
          omega
        by_contra! bad
        apply bad.not_ge
        apply final_bound hb hv hn hk
        intro x hx y hy gx gy a
        exact bad.not_ge (near hi hb he.le hv hn hk hx hy gx gy a)
      · unfold Tight at hb
        push Not at hb
        obtain ⟨A,B,hs,hb⟩ := hb
        exact bridge hi h he.le hv hs (le_antisymm (by omega) (h A B hs))
    · exact small G k (by omega)

end Gap.Order.Three
