import Even402

/-! The nucleus costs four vertices, while each appended pair costs
one. Together with the odd examples this attains the unrestricted envelope. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000
namespace Even402
open Finset SimpleGraph Upper402
variable {k : ℕ}

def pairs (k : ℕ) := univ.map (p k)

theorem mandatory {D : Finset (V k)} (hd : (graph k).IsKDominating 2 D) :
    c k 4 ∈ D := by
  by_contra out
  have b := hd _ out
  have sub : D.filter ((graph k).Adj (c k 4)) ⊆ (graph k).neighborFinset (c k 4) :=
    fun _ h => ((graph k).mem_neighborFinset _ _).mpr (mem_filter.mp h).2
  have h := b.trans (card_le_card sub)
  rw [card_neighborFinset_eq_degree,(bounds _ _).2.2.1.mpr rfl] at h
  omega

theorem force_pair {D : Finset (V k)} (hd : (graph k).IsKDominating 2 D) (i : Fin k) :
    ∃ t, p k (i,t) ∈ D := by
  by_cases h : p k (i,true) ∈ D
  · exact ⟨true,h⟩
  refine ⟨false,?_⟩
  by_contra n
  have sub : D.filter ((graph k).Adj (p k (i,true))) ⊆ (anchors true).map (c k) := by
    intro x hx
    obtain ⟨xd,e⟩ := mem_filter.mp hx
    have a := ((graph k).mem_neighborFinset _ _).mpr e
    rw [small,mem_insert] at a
    exact a.resolve_left (fun eq => n (eq ▸ xd))
  have b := (hd _ h).trans (card_le_card sub)
  rw [card_map,show (anchors true).card = 1 by decide] at b
  omega

theorem lower_pair {D : Finset (V k)} (hd : (graph k).IsKDominating 2 D) :
    k ≤ (D ∩ pairs k).card := by
  choose pick hp using force_pair hd
  let emb : Fin k ↪ V k :=
    ⟨fun i => p k (i,pick i),fun _ _ e => (Prod.mk.inj ((p k).injective e)).1⟩
  have hs : univ.map emb ⊆ D ∩ pairs k := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact mem_inter.mpr ⟨hp i,mem_map.mpr ⟨(i,pick i),mem_univ _,rfl⟩⟩
  simpa only [card_map,card_univ,Fintype.card_fin] using card_le_card hs

def ends : Finset (Fin 8) := {5,6,7}

theorem lower_core {D : Finset (V k)} (hd : (graph k).IsKDominating 2 D) :
    4 ≤ (D \ pairs k).card := by
  have inc {i : Fin 8} (h : c k i ∈ D) : c k i ∈ D \ pairs k :=
    mem_sdiff.mpr ⟨h,by simp [pairs,p_eq,c_eq]⟩
  let S := (D \ pairs k).erase (c k 4)
  have sz : S.card + 1 = (D \ pairs k).card := card_erase_add_one (inc (mandatory hd))
  by_contra! n
  have bound : S.card ≤ 2 := by omega
  have bel {i : Fin 8} (h : i ∈ ends) (e : c k i ∈ D) : c k i ∈ S := by
    have ne := (show ∀ i ∈ ends, i ≠ 4 by decide) i h
    exact mem_erase.mpr ⟨fun k' => ne ((c k).injective k'),inc e⟩
  obtain ⟨i,hi,miss⟩ : ∃ i ∈ ends, c k i ∉ D := by
    by_contra! all
    have sub : ends.map (c k) ⊆ S := by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact bel hi (all i hi)
    have h := card_le_card sub
    rw [card_map,show ends.card = 3 by decide] at h
    omega
  have sat {j : Fin 8} (hj : j ∈ ends) (out : c k j ∉ D) :
      D.filter ((graph k).Adj (c k j)) = S := by
    refine eq_of_subset_of_card_le ?_ (bound.trans (hd _ out))
    intro x hx
    obtain ⟨xd,e⟩ := mem_filter.mp hx
    have a := ((graph k).mem_neighborFinset _ _).mpr e
    have fact := (show ∀ j ∈ ends, j ≠ 0 ∧ j ∉ top ∧ 4 ∉ table j by decide) j hj
    rw [core,extra,if_neg fact.1,if_neg fact.2.1,union_empty] at a
    obtain ⟨y,hy,rfl⟩ := mem_map.mp a
    exact mem_erase.mpr ⟨fun eq => fact.2.2 ((c k).injective eq ▸ hy),inc xd⟩
  have none {j : Fin 8} (hj : j ∈ ends) : c k j ∉ D := by
    intro e
    have s := bel hj e
    rw [← sat hi miss] at s
    exact (show ∀ i ∈ ends, ∀ j ∈ ends, j ∉ table i by decide) i hi j hj (mem_filter.mp s).2
  have five := sat (j:=5) (by decide) (none (by decide))
  have seven := sat (j:=7) (by decide) (none (by decide))
  have sub : S ⊆ {c k 3} := by
    intro x hx
    have a := (mem_filter.mp (five.symm ▸ hx : x ∈ D.filter ((graph k).Adj (c k 5)))).2
    have b := (mem_filter.mp (seven.symm ▸ hx : x ∈ D.filter ((graph k).Adj (c k 7)))).2
    rw [mem_singleton]
    rcases x with j|⟨y,t⟩
    · exact congrArg (c k) ((show ∀ j, j ∈ table 5 → j ∈ table 7 → j = 3 by decide) j a b)
    exact ((show ∀ t, 5 ∉ anchors t by decide) t a).elim
  have b := hd _ miss
  rw [sat hi miss] at b
  have le := b.trans (card_le_card sub)
  rw [card_singleton] at le
  omega

def basis : Finset (Fin 8) := {0,1,3,4}
def chosen (k : ℕ) := basis.map (c k) ∪ side k false
theorem witness (k : ℕ) : (graph k).IsKDominating 2 (chosen k) := by
  have inc : basis.map (c k) ⊆ chosen k := subset_union_left
  have outer (i : Fin k) : p k (i,false) ∈ chosen k :=
    mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  intro x hx
  rcases x with j|⟨i,t⟩
  · have jb : j ∉ basis := fun h => hx (inc (mem_map_of_mem _ h))
    have h := (show ∀ j, j ∉ basis → 2 ≤ (basis.filter (fun a => a ∈ table j)).card by decide) j jb
    refine le_trans ?_ (card_le_card (filter_subset_filter _ inc))
    rw [filter_map,card_map]
    exact h
  cases t
  · exact (hx (outer i)).elim
  exact Global402.double (inc (mem_map_of_mem _ (show 0 ∈ basis by decide))) (outer i)
    (show 0 ∈ anchors true by decide) ⟨rfl,show true ≠ false by decide⟩ (by simp [c_eq,p_eq])

theorem gamma (k : ℕ) : (graph k).kDominationNumber 2 = k+4 := by
  apply le_antisymm
  · refine ((graph k).kDominationNumber_le_of_isKDominating (witness k)).trans
      ((card_union_le _ _).trans ?_)
    rw [card_map,show basis.card = 4 by decide,side,card_map,card_univ,Fintype.card_fin]
    omega
  have hex : {n | ∃ D : Finset (V k), (graph k).IsKDominating 2 D ∧ D.card = n}.Nonempty :=
    ⟨_,_,witness k,rfl⟩
  obtain ⟨D,hd,he⟩ := Nat.sInf_mem hex
  unfold kDominationNumber
  rw [← he,← card_sdiff_add_card_inter D (pairs k)]
  have := lower_core hd
  have := lower_pair hd
  omega

#print axioms lower_core
#print axioms gamma
end Even402

namespace Global402
open Finset SimpleGraph Upper402
variable {n : ℕ}

def Realises (n d : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
    Fintype.card α = n ∧ G.Connected ∧ G.minDegree = 1 ∧
    G.kDominationNumber 2 = rhs G + d

theorem attain (hn : 13 ≤ n) : Realises n ((n-12)/2) := by
  by_cases even : n%2=0
  · let k := (n-8)/2
    refine ⟨_,inferInstance,inferInstance,Even402.graph k,inferInstance,?_,Even402.connected k,
      Even402.minimum k,?_⟩
    · rw [Even402.order];unfold k;omega
    rw [Even402.gamma,Even402.right];unfold k;omega
  let k := (n-7)/2
  refine ⟨_,inferInstance,inferInstance,Linear402.G k 3,inferInstance,?_,Linear402.connected k 3,
    Linear402.minimum k 3,?_⟩
  · rw [Linear402.order];unfold k;omega
  rw [Linear402.gamma (by decide),Linear402.right (by decide)]
  unfold k
  omega

theorem exact_with_leaves (hn : 13 ≤ n) :
    Realises n ((n-12)/2) ∧
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      Fintype.card α = n → G.Connected → G.minDegree = 1 →
      G.kDominationNumber 2 ≤ rhs G + (n-12)/2 := by
  refine ⟨attain hn,?_⟩
  intro α _ _ G _ he hc hδ
  have := leaves G hc (by omega) hδ
  omega

theorem exact_maximum (hn : 29 ≤ n) :
    Realises n ((n-12)/2) ∧
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      Fintype.card α = n → G.Connected → G.kDominationNumber 2 ≤ rhs G + (n-12)/2 := by
  refine ⟨attain (by omega),?_⟩
  intro α _ _ G _ he hc
  have := upper G hc (by omega)
  omega

#print axioms attain
#print axioms exact_with_leaves
#print axioms Global402.exact_maximum
end Global402
