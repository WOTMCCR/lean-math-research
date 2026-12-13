module
public import EStats
public import ETipDemand
public import EClass

@[expose] public section
namespace Gap.Tip
open Finset SimpleGraph
variable {c t : ℕ}

open Chain (hit)

lemma lower (c t : ℕ) : 4*c+3+t ≤ (graph c t).kDominationNumber 2 := by
  have he : {k | ∃ D : Finset (V c t), (graph c t).IsKDominating 2 D ∧ D.card = k}.Nonempty :=
    ⟨_,univ,by simp [IsKDominating],rfl⟩
  obtain ⟨D,hD,hcard⟩ := Nat.sInf_mem he
  change D.card = (graph c t).kDominationNumber 2 at hcard
  let U := D.image Fin.val
  have htot : ∑ i ∈ range (6*c+4+t), hit U i = D.card := by
    have hu : U ⊆ range (6*c+4+t) := by
      intro j hj
      obtain ⟨v,_,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr v.isLt
    simp only [hit,sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hu,Nat.cast_id]
    exact card_image_of_injective _ Fin.val_injective
  have ht : ∀ i, 6*c+4 ≤ i → i < 6*c+4+t → hit U i = 1 := by
    intro i hi hi'
    exact force hD (x:=i) (z:=0) hi' (by
      rw [ext_row (by omega),ite_eq_right (by omega),ite_eq_right (by omega)])
  have ha := old_tail_cost hD
  have hb := hub_cost hD
  dsimp only at hb
  rw [tail_sum ht,show 6*c+4 = 6*c+2+1+1 by omega,sum_range_succ,sum_range_succ] at htot
  unfold U at htot
  omega

lemma build (r t : ℕ) :
    (graph (3*r) t).Connected ∧
    (graph (3*r) t).annihilationNumber+1+r ≤ (graph (3*r) t).kDominationNumber 2 := by
  have ha := Order.Three.ann_generic (connected (3*r) t) (by rw [Fintype.card_fin];omega)
  rw [total,loose,twos] at ha
  have hd := lower (3*r) t
  exact ⟨connected _ _,by omega⟩

lemma padding (n r : ℕ) (hn : 18*r+4 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card = n+3*r ∧ G.kDominationNumber 2 = G.annihilationNumber+1+r := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hn
  rw [show n = 6*(3*r)+4+t by omega]
  have ha := Gap.upper (connected (3*r) t) (by rw [Fintype.card_fin];omega)
  rw [total,Fintype.card_fin] at ha
  have hg := (build r t).2
  exact ⟨graph (3*r) t,inferInstance,(build r t).1,by rw [total];omega,by omega⟩

lemma base_three :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card = 3 ∧ G.kDominationNumber 2 = G.annihilationNumber+1 := by
  let G : SimpleGraph (Fin 3) := ⊤
  have hG : G.Connected := by
    refine G.connected_iff_exists_forall_reachable.mpr ⟨0,?_⟩
    intro v
    by_cases hv : v = 0
    · rw [hv]
    exact (show G.Adj 0 v from Ne.symm hv).reachable
  have he : G.edgeFinset.card = 3 := by decide +kernel
  have hd : ∀ v, G.degree v = 2 := by decide +kernel
  have ha : G.annihilationNumber ≤ 1 := by
    apply Finset.sup_le
    intro s hs
    obtain ⟨hm,hb⟩ := mem_filter.mp hs
    have hsub := Finset.mem_Iic.mp hm
    change s.sum ≤ G.edgeFinset.card at hb
    have hdeg (d : ℕ) (hd' : d ∈ s) : d = 2 := by
      obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hsub hd')
      exact hd _
    have two (S : Multiset ℕ) (hS : ∀ v ∈ S, v = 2) : S.sum = 2*S.card := by
      induction S using Multiset.induction_on with
      | empty => simp
      | cons v S ih =>
        have hv := hS v (by simp)
        have h' := ih (fun y hy => hS y (by simp [hy]))
        rw [Multiset.sum_cons,Multiset.card_cons]
        omega
    have := two s hdeg
    omega
  have hmin : {k | ∃ D : Finset (Fin 3), G.IsKDominating 2 D ∧ D.card = k}.Nonempty :=
    ⟨_,univ,by simp [IsKDominating],rfl⟩
  obtain ⟨D,hD,hcard⟩ := Nat.sInf_mem hmin
  change D.card = G.kDominationNumber 2 at hcard
  have hu := Gap.upper hG (by rw [Fintype.card_fin];decide)
  rw [he,Fintype.card_fin] at hu
  refine ⟨G,inferInstance,hG,he,?_⟩
  by_cases hall : ∀ v, v ∈ D
  · have : D = univ := eq_univ_iff_forall.mpr hall
    rw [this,card_univ,Fintype.card_fin] at hcard
    omega
  push Not at hall
  obtain ⟨x,hx⟩ := hall
  have := (hD x hx).trans (card_filter_le _ _)
  omega

end Gap.Tip
