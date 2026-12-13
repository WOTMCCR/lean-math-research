module
public import ELow

@[expose] public section
namespace Gap.Order.Three
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {J L : Finset V} {n : ℕ}

omit [DecidableEq V] in
lemma square_small (hc : S.card = 4) (hk : ∀ v ∈ S, k v = 3)
    (hp : size G k S = 2) (hb : edgesBetween G S J ≤ 2) :
    ∃ U ⊆ S, U.card = size G k S ∧
      (∀ v ∈ U, inside G U v + inside G J v + 2 ≤ k v) ∧
        edgesBetween G U J ≤ edgesBetween G S J - 2 := by
  let L := S.filter (fun v => inside G J v = 0)
  have hh : S.card ≤ L.card + edgesBetween G S J := by
    have hm (v : V) (_ : v ∈ S) : 1 ≤ (if inside G J v = 0 then 1 else 0) + inside G J v := by
      split <;> omega
    have := sum_le_sum hm
    rw [sum_const,smul_eq_mul,Nat.mul_one,sum_add_distrib,sum_boole,Nat.cast_id] at this
    exact this
  obtain ⟨U,hu,he⟩ := exists_subset_card_eq (show 2 ≤ L.card by omega)
  have h₁ := hu.trans (show L ⊆ S from filter_subset _ _)
  have h₂ (v : V) (hv : v ∈ U) : inside G J v = 0 := (mem_filter.mp (hu hv)).2
  refine ⟨U,h₁,he.trans hp.symm,?_,(sum_eq_zero h₂).le.trans (Nat.zero_le _)⟩
  intro v hv
  rw [h₂ v hv,hk v (h₁ hv)]
  have hlt : inside G U v < U.card := by
    exact card_lt_card ((ssubset_iff_of_subset (hood_sub G U v)).mpr ⟨v,hv,self_not_hood G U v⟩)
  omega

omit [DecidableEq V] in
lemma square_side (ha : A ⊆ S) (hc : A.card = 2) (hk : ∀ v ∈ S, k v = 3)
    (hp : size G k S = 2) (hz : ∀ v ∈ A, inside G A v = 0)
    (hb : edgesBetween G S J = 3) (he : edgesBetween G A J ≤ 1) :
    ∃ U ⊆ S, U.card = size G k S ∧
      (∀ v ∈ U, inside G U v + inside G J v + 2 ≤ k v) ∧
        edgesBetween G U J ≤ edgesBetween G S J - 2 := by
  refine ⟨A,ha,hc.trans hp.symm,?_,by omega⟩
  intro v hv
  rw [hk v (ha hv),hz v hv]
  have := (edge_at hv).trans he
  omega

lemma square_indep (ha : hood G S x = A) (hc : A.card = 2)
    (hy : y ∈ A) (hz : Disjoint A (hood G S y)) :
    ∀ v ∈ A, inside G A v = 0 := by
  intro v hv
  apply inside_absent
  intro w hw a
  have h₀ (w : V) (hw : w ∈ A) : ¬G.Adj y w := by
    intro h
    exact Finset.disjoint_left.mp hz hw (in_hood.mpr ⟨hood_sub G S x (ha.symm ▸ hw),h⟩)
  by_cases h₁ : v = y
  · exact h₀ w hw (h₁ ▸ a)
  by_cases h₂ : w = y
  · exact h₀ v hv (h₂ ▸ a.symm)
  have ht : ({y,v,w}:Finset V) ⊆ A := insert_subset hy (insert_subset hv (singleton_subset_iff.mpr hw))
  have hle := card_le_card ht
  rw [card_insert_of_notMem (by simp [Ne.symm h₁, Ne.symm h₂] :
    y ∉ ({v,w}:Finset V)),card_pair a.ne] at hle
  omega

lemma square (hh : 3 ≤ val G k S) (hc : S.card = 4) (ht : hood G S x ∪ hood G S y = S)
    (hx : x ∈ S) (hy : y ∈ S) (a : G.Adj x y)
    (hd : ∀ v ∈ S, inside G S v = 2) (hk : ∀ v ∈ S, k v = 3) : Rigid G k S := by
  have ha : arcs G S = 8 := by
    unfold arcs
    rw [sum_congr rfl (g:=fun _ => 2) hd,sum_const,smul_eq_mul,hc]
  have hb : bill wt k S = 56 := by
    unfold bill
    rw [sum_congr rfl (g:=fun _ => (14:ℤ)) (by intro v hv;rw [hk v hv];rfl),sum_const,
      nsmul_eq_mul,hc]
    decide
  have hf : Fits G k {x,y} := by
    intro v hv
    rcases mem_insert.mp hv with hv|hv
    · subst v;rw [hk x hx];have := pair_bound G a.ne;omega
    · rw [mem_singleton.mp hv,hk y hy,pair_comm x y];have := pair_bound G a.ne.symm;omega
  have h₁ := hf.le_size (insert_subset hx (singleton_subset_iff.mpr hy))
  rw [card_pair a.ne] at h₁
  unfold val phi at hh
  have hp : size G k S = 2 := by omega
  have cx : (hood G S x).card = 2 := hd x hx
  have cy : (hood G S y).card = 2 := hd y hy
  have hdis : Disjoint (hood G S x) (hood G S y) := by
    rw [← card_union_eq_card_add_card]
    rw [ht,hc,cx,cy]
  refine ⟨by unfold val phi;omega,fun v hv => Or.inr (hk v hv),ring_tile hc hd hk,?_⟩
  intro J _ he
  by_cases he' : edgesBetween G S J ≤ 2
  · exact square_small hc hk hp he'
  have hs := edges_union G hdis J
  rw [ht] at hs
  by_cases hm : edgesBetween G (hood G S x) J ≤ 1
  · exact square_side (hood_sub _ _ _) cx hk hp
      (square_indep (G:=G) (S:=S) (x:=x) (y:=y) rfl cx (in_hood.mpr ⟨hy,a⟩) hdis) (by omega) hm
  · exact square_side (hood_sub _ _ _) cy hk hp
      (square_indep (G:=G) (S:=S) (x:=y) (y:=x) rfl cy (in_hood.mpr ⟨hx,a.symm⟩) hdis.symm)
      (by omega) (by omega)

end Gap.Order.Three
