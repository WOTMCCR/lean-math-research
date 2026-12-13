import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# A family of counterexamples to Written on the Wall II, Conjecture 402

Attach k disjoint pairs to a hub and join the hub to the endpoints of a deleted clique edge.
The hub and one endpoint totally dominate the graph; 2-domination costs k+3.
An eleven-vertex example, a universal upper bound, and sharp asymptotics follow.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000

namespace Root402

open Finset SimpleGraph

abbrev P (k : ℕ) := Fin k × Bool
abbrev B (k : ℕ) := Fin (2*k+2)
abbrev V (k : ℕ) := Fin 3 ⊕ (P k ⊕ B k)

variable {k : ℕ}

def h (k : ℕ) : V k := Sum.inl 0
def u (k : ℕ) : V k := Sum.inl 1
def v (k : ℕ) : V k := Sum.inl 2
def petal (k : ℕ) : P k ↪ V k :=
  ⟨fun i => Sum.inr (Sum.inl i),fun _ _ e => Sum.inl.inj (Sum.inr.inj e)⟩
def bulk (k : ℕ) : B k ↪ V k :=
  ⟨fun i => Sum.inr (Sum.inr i),fun _ _ e => Sum.inr.inj (Sum.inr.inj e)⟩

theorem petal_apply (p : P k) : petal k p = Sum.inr (Sum.inl p) := rfl
theorem bulk_apply (i : B k) : bulk k i = Sum.inr (Sum.inr i) := rfl

def rel : V k → V k → Prop
  | .inl i, .inl j => (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)
  | .inl i, .inr (.inl _) => i = 0
  | .inr (.inl _), .inl i => i = 0
  | .inl i, .inr (.inr _) => i ≠ 0
  | .inr (.inr _), .inl i => i ≠ 0
  | .inr (.inl x), .inr (.inl y) => x.1 = y.1 ∧ x.2 ≠ y.2
  | .inr (.inr x), .inr (.inr y) => x ≠ y
  | .inr (.inl _), .inr (.inr _) => False
  | .inr (.inr _), .inr (.inl _) => False

instance decRel : DecidableRel (@rel k) := by
  rintro (i|x|a) (j|y|b) <;> unfold rel <;> infer_instance

def G (k : ℕ) : SimpleGraph (V k) where
  Adj := rel
  symm := by
    constructor
    rintro (i|x|a) (j|y|b) e
    · exact e.symm
    · exact e
    · exact e
    · exact e
    · exact ⟨e.1.symm,Ne.symm e.2⟩
    · exact False.elim e
    · exact e
    · exact False.elim e
    · exact Ne.symm e
  loopless := by
    constructor
    rintro (i|x|a) <;> simp [rel]

instance decAdj : DecidableRel (G k).Adj := decRel

theorem order (k : ℕ) : Fintype.card (V k) = 4*k+5 := by
  simp [V,P,B]
  omega

theorem connected (k : ℕ) : (G k).Connected := by
  have reach : ∀ x : V k, (G k).Reachable (h k) x := by
    have hu : (G k).Adj (h k) (u k) := Or.inl ⟨rfl,by decide⟩
    rintro (i|x|a)
    · fin_cases i
      · exact Reachable.refl _
      · exact hu.reachable
      · exact (show (G k).Adj (h k) (v k) from Or.inl ⟨rfl,by decide⟩).reachable
    · exact (show (G k).Adj (h k) (petal k x) from rfl).reachable
    · exact hu.reachable.trans (show (G k).Adj (u k) (bulk k a) by
        change (1:Fin 3) ≠ 0; decide).reachable
  exact (connected_iff (G k)).mpr ⟨fun x y => (reach x).symm.trans (reach y),⟨h k⟩⟩

def pairs (k : ℕ) := univ.map (petal k)
def fill (k : ℕ) := univ.map (bulk k)
def special (k : ℕ) : Finset (V k) := {u k,v k}
def big (k : ℕ) := special k ∪ fill k

theorem size_pairs (k : ℕ) : (pairs k).card = k*2 := by simp [pairs,P]
theorem size_fill (k : ℕ) : (fill k).card = 2*k+2 := by simp [fill,B]
theorem size_special (k : ℕ) : (special k).card = 2 := by simp [special,u,v]
theorem size_big (k : ℕ) : (big k).card = 2*k+4 := by
  have hd : Disjoint (special k) (fill k) := by simp [special,u,v,fill,bulk_apply]
  rw [big,card_union_of_disjoint hd,size_special,size_fill]
  omega

theorem mem_big_bulk (i : B k) : bulk k i ∈ big k := mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩)

theorem nh_h (k : ℕ) : (G k).neighborFinset (h k) = special k ∪ pairs k := by
  ext x
  rw [mem_neighborFinset]
  rcases x with i|⟨j,b⟩|z
  · fin_cases i <;> simp [G,rel,h,special,u,v,pairs,petal_apply]
  · cases b <;> simp [G,rel,h,special,u,v,pairs,petal_apply]
  · simp [G,rel,h,special,u,v,pairs,petal_apply]

theorem nh_u (k : ℕ) : (G k).neighborFinset (u k) = insert (h k) (fill k) := by
  ext x
  rw [mem_neighborFinset]
  rcases x with i|p|z <;> simp [G,rel,h,u,fill,bulk_apply]

theorem nh_v (k : ℕ) : (G k).neighborFinset (v k) = insert (h k) (fill k) := by
  ext x
  rw [mem_neighborFinset]
  rcases x with i|p|z <;> simp [G,rel,h,v,fill,bulk_apply]

theorem nh_p (i : Fin k) (b : Bool) :
    (G k).neighborFinset (petal k (i,b)) = {h k,petal k (i,!b)} := by
  ext x
  rw [mem_neighborFinset]
  rcases x with j|⟨j,c⟩|z
  · simp [G,rel,h,petal_apply]
  · cases b <;> cases c <;> simp [G,rel,h,petal_apply,eq_comm]
  · simp [G,rel,h,petal_apply]

theorem nh_b (i : B k) :
    (G k).neighborFinset (bulk k i) = (big k).erase (bulk k i) := by
  ext x
  rw [mem_neighborFinset]
  rcases x with j|p|z
  · fin_cases j <;> simp [G,rel,bulk_apply,big,special,u,v,fill]
  · simp [G,rel,bulk_apply,big,special,u,v,fill]
  · simp [G,rel,bulk_apply,big,special,u,v,fill,ne_comm]

theorem deg_h (k : ℕ) : (G k).degree (h k) = 2*k+2 := by
  have hd : Disjoint (special k) (pairs k) := by simp [special,u,v,pairs,petal_apply]
  rw [← card_neighborFinset_eq_degree,nh_h,card_union_of_disjoint hd,size_special,size_pairs]
  omega
theorem deg_u (k : ℕ) : (G k).degree (u k) = 2*k+3 := by
  rw [← card_neighborFinset_eq_degree,nh_u,card_insert_of_notMem (by simp [h,fill,bulk_apply]),size_fill]
theorem deg_v (k : ℕ) : (G k).degree (v k) = 2*k+3 := by
  rw [← card_neighborFinset_eq_degree,nh_v,card_insert_of_notMem (by simp [h,fill,bulk_apply]),size_fill]
theorem deg_p (i : Fin k) (b : Bool) : (G k).degree (petal k (i,b)) = 2 := by
  rw [← card_neighborFinset_eq_degree,nh_p]
  simp [h,petal_apply]
theorem deg_b (i : B k) : (G k).degree (bulk k i) = 2*k+3 := by
  rw [← card_neighborFinset_eq_degree,nh_b,card_erase_of_mem (mem_big_bulk i),size_big]
  omega

theorem classify (x : V k) : x = h k ∨ x = u k ∨ x = v k ∨
    (∃ i b, x = petal k (i,b)) ∨ (∃ j, x = bulk k j) := by
  rcases x with i|⟨i,b⟩|j
  · fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i,b,rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j,rfl⟩)))

theorem min_degree (hk : 1 ≤ k) : (G k).minDegree = 2 := by
  apply le_antisymm
  · exact ((G k).minDegree_le_degree (petal k (⟨0,hk⟩,true))).trans (deg_p _ _).le
  · apply (G k).le_minDegree_of_forall_le_degree
    intro x
    rcases classify x with rfl|rfl|rfl|⟨i,b,rfl⟩|⟨j,rfl⟩
    · rw [deg_h]; omega
    · rw [deg_u]; omega
    · rw [deg_v]; omega
    · rw [deg_p]
    · rw [deg_b]; omega

theorem max_degree (k : ℕ) : (G k).maxDegree = 2*k+3 := by
  apply le_antisymm
  · apply (G k).maxDegree_le_of_forall_degree_le
    intro x
    rcases classify x with rfl|rfl|rfl|⟨i,b,rfl⟩|⟨j,rfl⟩
    · rw [deg_h]; omega
    · rw [deg_u]
    · rw [deg_v]
    · rw [deg_p]; omega
    · rw [deg_b]
  · exact (deg_u k).ge.trans ((G k).degree_le_maxDegree (u k))

def Ad (k : ℕ) := univ.filter fun x => (G k).degree x = (G k).minDegree
def AD (k : ℕ) := univ.filter fun x => (G k).degree x = (G k).maxDegree
def I (k : ℕ) := (Ad k).filter fun x => ∀ y ∈ Ad k, ¬ (G k).Adj x y
def X (k : ℕ) := univ.filter fun x => ((AD k).filter ((G k).Adj x)).card = 1

theorem mem_pairs (p : P k) : petal k p ∈ pairs k := mem_map.mpr ⟨p,mem_univ _,rfl⟩

theorem min_vertices (hk : 1 ≤ k) : Ad k = pairs k := by
  ext x
  simp only [Ad,mem_filter,mem_univ,true_and,min_degree hk]
  rcases classify x with rfl|rfl|rfl|⟨i,b,rfl⟩|⟨j,rfl⟩
  · rw [deg_h]; simp [pairs,h,petal_apply]; omega
  · rw [deg_u]; simp [pairs,u,petal_apply]
  · rw [deg_v]; simp [pairs,v,petal_apply]
  · exact iff_of_true (deg_p _ _) (mem_pairs _)
  · rw [deg_b]; simp [pairs,bulk_apply,petal_apply]

theorem max_vertices (k : ℕ) : AD k = big k := by
  ext x
  simp only [AD,mem_filter,mem_univ,true_and,max_degree]
  rcases classify x with rfl|rfl|rfl|⟨i,b,rfl⟩|⟨j,rfl⟩
  · rw [deg_h]; simp [big,special,h,u,v,fill,bulk_apply]
  · rw [deg_u]; simp [big,special]
  · rw [deg_v]; simp [big,special]
  · rw [deg_p]; simp [big,special,u,v,fill,petal_apply,bulk_apply]
  · exact iff_of_true (deg_b j) (mem_big_bulk j)

theorem isolates (hk : 1 ≤ k) : I k = ∅ := by
  rw [I,min_vertices hk]
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hp,hn⟩ := mem_filter.mp hx
  obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_map.mp hp
  apply hn (petal k (i,!b)) (mem_pairs _)
  exact ⟨rfl,by cases b <;> simp⟩

theorem neighbor_filter (D : Finset (V k)) (x : V k) :
    D.filter ((G k).Adj x) = D ∩ (G k).neighborFinset x := by
  ext y; simp only [mem_filter,mem_inter,mem_neighborFinset]

theorem exceptional (k : ℕ) : X k = ∅ := by
  apply eq_empty_of_forall_notMem
  intro x hx
  have hn := (mem_filter.mp hx).2
  rw [max_vertices,neighbor_filter] at hn
  have hs : special k ⊆ big k := subset_union_left
  have hf : fill k ⊆ big k := subset_union_right
  rcases classify x with rfl|rfl|rfl|⟨i,b,rfl⟩|⟨j,rfl⟩
  · rw [nh_h] at hn
    have ht : special k ⊆ big k ∩ (special k ∪ pairs k) := subset_inter hs subset_union_left
    have hw := card_le_card ht
    rw [size_special,hn] at hw
    omega
  · rw [nh_u] at hn
    have hw := card_le_card (subset_inter hf (subset_insert (h k) _))
    rw [size_fill,hn] at hw
    omega
  · rw [nh_v] at hn
    have hw := card_le_card (subset_inter hf (subset_insert (h k) _))
    rw [size_fill,hn] at hw
    omega
  · rw [nh_p] at hn
    have hd : Disjoint (big k) {h k, petal k (i,!b)} := by
      simp [big,special,h,u,v,fill,bulk_apply,petal_apply]
    rw [disjoint_iff_inter_eq_empty.mp hd, card_empty] at hn
    omega
  · rw [nh_b,inter_eq_right.mpr (erase_subset _ _),card_erase_of_mem (mem_big_bulk j),
      size_big] at hn
    omega

theorem total_witness (k : ℕ) :
    (G k).IsTotalNDominatingSet 2 {h k,u k} := by
  constructor
  · intro x
    have hh : h k ∈ (({h k,u k} : Finset (V k)) : Set (V k)) := by simp
    have hu : u k ∈ (({h k,u k} : Finset (V k)) : Set (V k)) := by simp
    rcases classify x with rfl|rfl|rfl|⟨i,b,rfl⟩|⟨j,rfl⟩
    · exact ⟨_,hu,Or.inl ⟨rfl,by decide⟩⟩
    · exact ⟨_,hh,Or.inr ⟨rfl,by decide⟩⟩
    · exact ⟨_,hh,Or.inr ⟨rfl,by decide⟩⟩
    · exact ⟨_,hh,rfl⟩
    · exact ⟨_,hu,by change (1 : Fin 3) ≠ 0; decide⟩
  · simp [h,u]

theorem total_eq (k : ℕ) : (G k).totalDominationNumber = 2 := by
  let S : Set ℕ := {n | ∃ D : Finset (V k), (G k).IsTotalNDominatingSet n D}
  have hw : 2 ∈ S := ⟨_,total_witness k⟩
  change sInf S = 2
  apply le_antisymm (Nat.sInf_le hw)
  obtain ⟨D,hD⟩ := Nat.sInf_mem (show S.Nonempty from ⟨2,hw⟩)
  rw [← hD.card_eq]
  obtain ⟨x,hx,_⟩ := hD.isTotalDominating (h k)
  obtain ⟨y,hy,he⟩ := hD.isTotalDominating x
  exact one_lt_card_iff.mpr ⟨x,y,hx,hy,he.ne⟩

theorem nonpair_h (k : ℕ) : h k ∉ big k := by
  simp [big,h,special,u,v,fill,bulk_apply]

theorem nonpair_p (p : P k) : petal k p ∉ big k := by
  simp [big,petal_apply,special,u,v,fill,bulk_apply]

theorem forced {D : Finset (V k)} (hd : (G k).IsKDominating 2 D)
    (i : Fin k) (b : Bool) (hout : petal k (i,b) ∉ D) :
    h k ∈ D ∧ petal k (i,!b) ∈ D := by
  have hc := hd _ hout
  rw [neighbor_filter,nh_p] at hc
  have hsub : D ∩ {h k,petal k (i,!b)} = {h k,petal k (i,!b)} := by
    apply eq_of_subset_of_card_le inter_subset_right
    simpa [h,petal_apply] using hc
  have ht : ({h k,petal k (i,!b)} : Finset (V k)) ⊆ D := inter_eq_right.mp hsub
  exact ⟨ht (by simp),ht (by simp)⟩

theorem small_lb {D : Finset (V k)} (hd : (G k).IsKDominating 2 D) (hk : 1 ≤ k) :
    k+1 ≤ (D \ big k).card := by
  by_cases hh : h k ∈ D
  · have hchoice (i : Fin k) : ∃ b : Bool, petal k (i,b) ∈ D := by
      by_cases hb : petal k (i,true) ∈ D
      · exact ⟨true,hb⟩
      · exact ⟨_,(forced hd i true hb).2⟩
    choose pick hpick using hchoice
    let emb : Fin k ↪ V k :=
      ⟨fun i => petal k (i,pick i),fun _ _ e => (Prod.mk.inj ((petal k).injective e)).1⟩
    have hn : h k ∉ univ.map emb := by
      rintro hm
      obtain ⟨i,_,hi⟩ := mem_map.mp hm
      change petal k (i,pick i) = h k at hi
      simp [petal_apply,h] at hi
    have hs : insert (h k) (univ.map emb) ⊆ D \ big k := by
      intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact mem_sdiff.mpr ⟨hh,nonpair_h _⟩
      · obtain ⟨i,_,rfl⟩ := mem_map.mp hx
        exact mem_sdiff.mpr ⟨hpick i,nonpair_p _⟩
    simpa only [card_insert_of_notMem hn,card_map,card_univ,Fintype.card_fin] using card_le_card hs
  · have hs : pairs k ⊆ D \ big k := by
      intro x hx
      obtain ⟨⟨i,b⟩,_,rfl⟩ := mem_map.mp hx
      refine mem_sdiff.mpr ⟨?_,nonpair_p _⟩
      by_contra hn
      exact hh (forced hd i b hn).1
    have hc := card_le_card hs
    rw [size_pairs] at hc
    omega

theorem big_lb {D : Finset (V k)} (hd : (G k).IsKDominating 2 D) :
    2 ≤ (D ∩ big k).card := by
  by_cases hf : fill k ⊆ D
  · have hs : fill k ⊆ D ∩ big k := subset_inter hf subset_union_right
    have hc := card_le_card hs
    rw [size_fill] at hc
    omega
  · obtain ⟨x,hx,hn⟩ := not_subset.mp hf
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    have hc := hd _ hn
    rw [neighbor_filter,nh_b] at hc
    refine hc.trans (card_le_card ?_)
    intro y hy
    exact mem_inter.mpr ⟨(mem_inter.mp hy).1,mem_of_mem_erase (mem_inter.mp hy).2⟩

theorem gamma_lb (hk : 1 ≤ k) : k+3 ≤ (G k).kDominationNumber 2 := by
  have hex : {n | ∃ D : Finset (V k), (G k).IsKDominating 2 D ∧ D.card = n}.Nonempty :=
    ⟨_,univ,by simp [IsKDominating],rfl⟩
  obtain ⟨D,hd,he⟩ := Nat.sInf_mem hex
  unfold kDominationNumber
  rw [← he,← card_sdiff_add_card_inter D (big k)]
  have := small_lb hd hk
  have := big_lb hd
  omega

def oddPetals (k : ℕ) : Fin k ↪ V k :=
  ⟨fun i => petal k (i,true),fun _ _ e => (Prod.mk.inj ((petal k).injective e)).1⟩

def witness (k : ℕ) : Finset (V k) := insert (h k) (special k ∪ univ.map (oddPetals k))

theorem witness_dominates (k : ℕ) : (G k).IsKDominating 2 (witness k) := by
  have hh : h k ∈ witness k := mem_insert_self _ _
  have hu : u k ∈ witness k := by simp [witness,special]
  have hv : v k ∈ witness k := by simp [witness,special]
  have hp (i : Fin k) : petal k (i,true) ∈ witness k :=
    mem_insert_of_mem (mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
  intro x hx
  rcases classify x with rfl|rfl|rfl|⟨i,b,rfl⟩|⟨j,rfl⟩
  · exact (hx hh).elim
  · exact (hx hu).elim
  · exact (hx hv).elim
  · cases b
    · apply one_lt_card_iff.mpr
      exact ⟨h k,petal k (i,true),mem_filter.mpr ⟨hh,rfl⟩,
        mem_filter.mpr ⟨hp i,rfl,by change false ≠ true; decide⟩,by simp [h,petal_apply]⟩
    · exact (hx (hp i)).elim
  · apply one_lt_card_iff.mpr
    exact ⟨u k,v k,mem_filter.mpr ⟨hu,by change (1:Fin 3) ≠ 0; decide⟩,
      mem_filter.mpr ⟨hv,by change (2:Fin 3) ≠ 0; decide⟩,by simp [u,v]⟩

theorem gamma_eq (hk : 1 ≤ k) : (G k).kDominationNumber 2 = k+3 := by
  apply le_antisymm _ (gamma_lb hk)
  refine ((G k).kDominationNumber_le_of_isKDominating (witness_dominates k)).trans ?_
  have hc := card_union_le (special k) (univ.map (oddPetals k))
  rw [size_special,card_map,card_univ,Fintype.card_fin] at hc
  unfold witness
  exact (card_insert_le _ _).trans (by omega)

theorem parameters (hk : 1 ≤ k) :
    (G k).Connected ∧ Fintype.card (V k) = 4*k+5 ∧
    (G k).minDegree = 2 ∧ (G k).maxDegree = 2*k+3 ∧
    (I k).card = 0 ∧ (X k).card = 0 ∧
    (G k).totalDominationNumber = 2 ∧ (G k).kDominationNumber 2 = k+3 :=
  ⟨connected k,order k,min_degree hk,max_degree k,
    by rw [isolates hk,card_empty],by rw [exceptional,card_empty],total_eq k,gamma_eq hk⟩

theorem exact_gap (hk : 1 ≤ k) :
    (G k).kDominationNumber 2 - 2 * ((I k).card + (X k).card + (G k).totalDominationNumber)
      = k-1 := by
  rw [gamma_eq hk,isolates hk,exceptional,total_eq,card_empty]
  omega

theorem unbounded (t : ℕ) : ∃ k, (G k).Connected ∧ 2 < Fintype.card (V k) ∧
    (G k).kDominationNumber 2 = 2 * ((I k).card + (X k).card + (G k).totalDominationNumber) + t := by
  refine ⟨t+1,connected _,by rw [order]; omega,?_⟩
  rw [gamma_eq (by omega),isolates (by omega),exceptional,total_eq,card_empty]
  omega

theorem thirteen : Fintype.card (V 2) = 13 ∧ (G 2).Connected ∧
    (G 2).kDominationNumber 2 = 5 ∧ (G 2).totalDominationNumber = 2 ∧
    (I 2).card = 0 ∧ (X 2).card = 0 := by
  obtain ⟨hc,hn,_,_,hi,hx,ht,hg⟩ := parameters (k:=2) (by decide)
  exact ⟨hn,hc,hg,ht,hi,hx⟩

theorem failure (hk : 2 ≤ k) :
    ¬ (G k).kDominationNumber 2 ≤
      2 * ((I k).card + (X k).card + (G k).totalDominationNumber) := by
  have := exact_gap (by omega : 1 ≤ k)
  omega

theorem not_conjecture402 :
    ¬ (∀ {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
      let AD := Finset.univ.filter fun v => G.degree v = G.maxDegree
      G.kDominationNumber 2 ≤ 2 * ((Ad.filter fun v => ∀ u ∈ Ad, ¬ G.Adj v u).card +
        (Finset.univ.filter fun v => (AD.filter (G.Adj v)).card = 1).card +
        G.totalDominationNumber)) := by
  intro h
  exact failure (k:=2) (by decide) (h (G 2) (connected 2) (by rw [order];decide))

#print axioms connected
#print axioms isolates
#print axioms exceptional
#print axioms total_eq
#print axioms gamma_eq
#print axioms parameters
#print axioms exact_gap
#print axioms unbounded
#print axioms thirteen
#print axioms failure
#print axioms not_conjecture402

end Root402

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace Eleven402
open Finset SimpleGraph

abbrev V := Fin 11

def N (x : V) : Finset V :=
  match x.val with
  | 0 => {1,2,3,4,5,6}
  | 1 => {0,7,8,9,10}
  | 2 => {0,3,7}
  | 3 => {0,2,7}
  | 4 => {0,7,8}
  | 5 => {0,7,8}
  | 6 => {0,7,8}
  | 7 => {1,2,3,4,5,6}
  | 8 => {1,4,5,6}
  | 9 => {1,10}
  | _ => {1,9}

def G : SimpleGraph V where
  Adj x y := y ∈ N x
  symm := ⟨by exact (show ∀ x y : V, y ∈ N x → x ∈ N y by decide +kernel)⟩
  loopless := ⟨by exact (show ∀ x : V, x ∉ N x by decide +kernel)⟩

instance : DecidableRel G.Adj := fun x y => inferInstanceAs (Decidable (y ∈ N x))

def Ad := univ.filter fun x => G.degree x = G.minDegree
def AD := univ.filter fun x => G.degree x = G.maxDegree
def I := Ad.filter fun x => ∀ y ∈ Ad, ¬ G.Adj x y
def X := univ.filter fun x => (AD.filter (G.Adj x)).card = 1

theorem degrees : G.minDegree = 2 ∧ G.maxDegree = 6 ∧ Ad = {9,10} ∧
    AD = {0,7} ∧ I.card = 0 ∧ X.card = 0 := by
  decide +kernel

theorem td : G.IsTotalNDominatingSet 2 {0,1} := by
  constructor
  · change ∀ x, ∃ y ∈ ({0,1} : Finset V), G.Adj x y
    decide +kernel
  · decide

theorem connected : G.Connected := by
  have reach : ∀ x, G.Reachable 0 x := by
    intro x
    obtain ⟨y,hy,hxy⟩ := td.isTotalDominating x
    change y ∈ ({0,1} : Finset V) at hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact hxy.symm.reachable
    · exact (show G.Adj 0 1 by decide).reachable.trans hxy.symm.reachable
  exact (connected_iff G).mpr ⟨fun x y => (reach x).symm.trans (reach y),inferInstance⟩

theorem total : G.totalDominationNumber = 2 := by
  let S : Set ℕ := {n | ∃ D : Finset V, G.IsTotalNDominatingSet n D}
  have hw : 2 ∈ S := ⟨_,td⟩
  change sInf S = 2
  apply le_antisymm (Nat.sInf_le hw)
  obtain ⟨D,hD⟩ := Nat.sInf_mem (show S.Nonempty from ⟨2,hw⟩)
  rw [← hD.card_eq]
  obtain ⟨x,hx,_⟩ := hD.isTotalDominating 0
  obtain ⟨y,hy,he⟩ := hD.isTotalDominating x
  exact one_lt_card_iff.mpr ⟨x,y,hx,hy,he.ne⟩

theorem lower : ∀ D : Finset V, 5 ≤ D.card ∨ ¬G.IsKDominating 2 D := by
  decide +kernel

theorem gamma : G.kDominationNumber 2 = 5 := by
  have hw : G.IsKDominating 2 {0,1,2,8,9} := by decide +kernel
  apply le_antisymm ((G.kDominationNumber_le_of_isKDominating hw).trans (by decide))
  have hex : {n | ∃ D : Finset V, G.IsKDominating 2 D ∧ D.card = n}.Nonempty :=
    ⟨_,_,hw,rfl⟩
  obtain ⟨D,hd,he⟩ := Nat.sInf_mem hex
  unfold kDominationNumber
  rw [← he]
  exact (lower D).resolve_right (not_not.mpr hd)

theorem eleven : Fintype.card V = 11 ∧ G.Connected ∧ G.kDominationNumber 2 = 5 ∧
    G.totalDominationNumber = 2 ∧ I.card = 0 ∧ X.card = 0 ∧
    ¬G.kDominationNumber 2 ≤ 2*(I.card + X.card + G.totalDominationNumber) := by
  obtain ⟨_,_,_,_,hi,hx⟩ := degrees
  exact ⟨by decide,connected,gamma,total,hi,hx,by rw [gamma,total,hi,hx]; decide⟩

#print axioms degrees
#print axioms connected
#print axioms total
#print axioms lower
#print axioms gamma
#print axioms eleven
end Eleven402

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
namespace Upper402
open SimpleGraph Finset

variable {α : Type*} [Fintype α] (G : SimpleGraph α) [DecidableRel G.Adj]

theorem extension_bound {F : Finset α} {k : ℕ}
    (hf : G.IsKDominating k F) (hdeg : ∀ x ∉ F, k+1 ≤ G.degree x) :
    2 * G.kDominationNumber (k+1) ≤ Fintype.card α + F.card := by
  classical
  let sizes : Set ℕ :=
    {n | ∃ S : Finset α, F ⊆ S ∧ G.IsKDominating (k+1) S ∧ S.card = n}
  have hex : sizes.Nonempty :=
    ⟨_,univ,subset_univ _,by simp [IsKDominating],rfl⟩
  obtain ⟨S,hsub,hs,hsize⟩ := Nat.sInf_mem hex
  have out (x : α) (hx : x ∈ S) (hn : x ∉ F) : ∃ y ∉ S, G.Adj x y := by
    by_contra! bad
    have he : G.IsKDominating (k+1) (S.erase x) := by
      intro z hz
      by_cases hzx : z = x
      · subst z
        have sub : G.neighborFinset x ⊆ (S.erase x).filter (G.Adj x) := by
          intro y hy
          have hxy := (G.mem_neighborFinset x y).mp hy
          exact mem_filter.mpr ⟨mem_erase.mpr ⟨hxy.ne.symm,Classical.byContradiction fun h => bad y h hxy⟩,hxy⟩
        have := card_le_card sub
        rw [card_neighborFinset_eq_degree] at this
        exact (hdeg x hn).trans this
      · have hzn : z ∉ S := fun h => hz (mem_erase.mpr ⟨hzx,h⟩)
        refine (hs z hzn).trans (card_le_card ?_)
        intro y hy
        obtain ⟨hys,hzy⟩ := mem_filter.mp hy
        have hyx : y ≠ x := by
          rintro rfl
          exact bad z hzn hzy.symm
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨hyx,hys⟩,hzy⟩
    have hs' : F ⊆ S.erase x := by
      intro y hy
      exact mem_erase.mpr ⟨by rintro rfl; contradiction,hsub hy⟩
    have hmin : sInf sizes ≤ (S.erase x).card := Nat.sInf_le ⟨_,hs',he,rfl⟩
    exact (not_le_of_gt (card_erase_lt_of_mem hx)) (hsize ▸ hmin)
  let C := F ∪ (univ \ S)
  have hc : G.IsKDominating (k+1) C := by
    intro x hx
    have hxf : x ∉ F := fun h => hx (mem_union_left _ h)
    have hxs : x ∈ S := by
      by_contra hh
      exact hx (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hh⟩))
    obtain ⟨y,hy,hxy⟩ := out x hxs hxf
    have hne : y ∉ F.filter (G.Adj x) := fun h => hy (hsub (mem_filter.mp h).1)
    have hu : insert y (F.filter (G.Adj x)) ⊆ C.filter (G.Adj x) := by
      apply insert_subset
      · exact mem_filter.mpr ⟨mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,hy⟩),hxy⟩
      · exact filter_subset_filter _ subset_union_left
    have hh := card_le_card hu
    rw [card_insert_of_notMem hne] at hh
    exact (Nat.succ_le_succ (hf x hxf)).trans hh
  have b₁ := G.kDominationNumber_le_of_isKDominating hs
  have b₂ := (G.kDominationNumber_le_of_isKDominating hc).trans (card_union_le F (univ \ S))
  have c := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at c
  omega

variable [DecidableEq α]

def minLayer := univ.filter fun v => G.degree v = G.minDegree
def maxLayer := univ.filter fun v => G.degree v = G.maxDegree
def I := (minLayer G).filter fun v => ∀ u ∈ minLayer G, ¬ G.Adj v u
def X := univ.filter fun v => ((maxLayer G).filter (G.Adj v)).card = 1

noncomputable def rhs := 2 * ((I G).card + (X G).card + G.totalDominationNumber)

omit [DecidableEq α] [DecidableRel G.Adj] in
theorem total_min [Nontrivial α] (hc : G.Connected) :
    ∃ D : Finset α, G.IsTotalDominating D ∧ D.card = G.totalDominationNumber ∧ 2 ≤ D.card := by
  let S : Set ℕ := {n | ∃ D : Finset α, G.IsTotalNDominatingSet n D}
  have hex : S.Nonempty := by
    refine ⟨_,univ,⟨?_,rfl⟩⟩
    intro x
    obtain ⟨y,hxy⟩ := hc.preconnected.exists_adj_of_nontrivial x
    exact ⟨y,mem_univ _,hxy⟩
  obtain ⟨D,hd⟩ := Nat.sInf_mem hex
  refine ⟨D,hd.isTotalDominating,hd.card_eq,?_⟩
  obtain ⟨x,hx,_⟩ := hd.isTotalDominating (Classical.arbitrary α)
  obtain ⟨y,hy,he⟩ := hd.isTotalDominating x
  exact one_lt_card_iff.mpr ⟨x,y,hx,hy,he.ne⟩

theorem total_bound [Nontrivial α] (hc : G.Connected) :
    2 * G.kDominationNumber 2 ≤ Fintype.card α + G.totalDominationNumber + (I G).card := by
  obtain ⟨D,hd,he,_⟩ := total_min G hc
  have hf : G.IsKDominating 1 (D ∪ I G) := by
    intro x _
    obtain ⟨y,hy,hxy⟩ := hd x
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_union_left _ hy,hxy⟩⟩
  have hdeg : ∀ x ∉ D ∪ I G, 1 + 1 ≤ G.degree x := by
    intro x hx
    by_contra! hlow
    have hm := hc.preconnected.minDegree_pos_of_nontrivial
    have hle := G.minDegree_le_degree x
    have hmin : x ∈ minLayer G := mem_filter.mpr ⟨mem_univ _,by omega⟩
    apply hx
    apply mem_union_right
    unfold I
    rw [mem_filter]
    refine ⟨hmin,?_⟩
    intro y hy hxy
    have hdg := (mem_filter.mp hy).2
    obtain ⟨z,hz,hyz⟩ := hd y
    have hzx : z ≠ x := by
      rintro rfl
      exact hx (mem_union_left _ hz)
    have h2 : 1 < (G.neighborFinset y).card :=
      one_lt_card_iff.mpr ⟨z,x,(G.mem_neighborFinset y z).mpr hyz,(G.mem_neighborFinset y x).mpr hxy.symm,hzx⟩
    rw [card_neighborFinset_eq_degree] at h2
    omega
  have hb := extension_bound G hf hdeg
  change 2 * G.kDominationNumber 2 ≤ Fintype.card α + (D ∪ I G).card at hb
  have := card_union_le D (I G)
  omega

theorem upper (hc : G.Connected) (hn : 2 < Fintype.card α) :
    2 * G.kDominationNumber 2 + 6 ≤ Fintype.card α + 2 * rhs G := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨D,_,he,h2⟩ := total_min G hc
  have := total_bound G hc
  unfold rhs
  omega

theorem defect (hc : G.Connected) (hn : 2 < Fintype.card α)
    {t : ℕ} (ht : G.kDominationNumber 2 = rhs G + t) :
    2*t + 6 ≤ Fintype.card α := by
  have := upper G hc hn
  omega

#print axioms extension_bound
#print axioms total_bound
#print axioms upper
#print axioms defect
end Upper402

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1300000
namespace Linear402
open Finset SimpleGraph Upper402
abbrev V (k m : ℕ) := Fin 4 ⊕ Fin m ⊕ (Fin k × Bool)
variable {k m : ℕ}

def g (k m : ℕ) : V k m := .inl 0
def a (k m : ℕ) : V k m := .inl 1
def b (k m : ℕ) : V k m := .inl 2
def leaf (k m : ℕ) : V k m := .inl 3

def w (k m : ℕ) : Fin m ↪ V k m :=
  ⟨fun i => .inr (.inl i),fun _ _ he => Sum.inl.inj (Sum.inr.inj he)⟩
def pair (k m : ℕ) : (Fin k × Bool) ↪ V k m :=
  ⟨fun i => .inr (.inr i),fun _ _ he => Sum.inr.inj (Sum.inr.inj he)⟩
def row (k m : ℕ) (t : Bool) : Fin k ↪ V k m :=
  ⟨fun i => pair k m (i,t),fun _ _ he => (Prod.mk.inj ((pair k m).injective he)).1⟩

theorem w_eq (i : Fin m) : w k m i = Sum.inr (Sum.inl i) := rfl
theorem pair_eq (p : Fin k × Bool) : pair k m p = Sum.inr (Sum.inr p) := rfl
theorem row_eq (i : Fin k) (t : Bool) : row k m t i = Sum.inr (Sum.inr (i,t)) := rfl

def W (k m : ℕ) := univ.map (w k m)
def side (k m : ℕ) (t : Bool) := univ.map (row k m t)
def pairs (k m : ℕ) := univ.map (pair k m)
def high (k m : ℕ) : Finset (V k m) := {a k m,b k m}

def twin (i : Fin 4) : Prop := i = 1 ∨ i = 2
instance : DecidablePred twin := fun i => by unfold twin; infer_instance

def rel : V k m → V k m → Prop
  | .inl i,.inl j => (i=0 ∧ j≠0) ∨ (j=0 ∧ i≠0)
  | .inl i,.inr (.inl _) => twin i
  | .inr (.inl _),.inl i => twin i
  | .inl i,.inr (.inr p) => if p.2 then twin i else i=0
  | .inr (.inr p),.inl i => if p.2 then twin i else i=0
  | .inr (.inr x),.inr (.inr y) => x.1 = y.1 ∧ x.2 ≠ y.2
  | .inr (.inl _),.inr _ => False
  | .inr (.inr _),.inr (.inl _) => False

instance : DecidableRel (@rel k m) := by
  rintro (i|i|i) (j|j|j) <;> unfold rel <;> infer_instance

def G (k m : ℕ) : SimpleGraph (V k m) where
  Adj := rel
  symm := by
    constructor
    rintro (i|i|i) (j|j|j) e
    · exact e.symm
    · exact e
    · exact e
    · exact e
    · exact False.elim e
    · exact False.elim e
    · exact e
    · exact False.elim e
    · exact ⟨e.1.symm,Ne.symm e.2⟩
  loopless := by
    constructor
    rintro (i|i|i) <;> simp [rel]

instance : DecidableRel (G k m).Adj := inferInstanceAs (DecidableRel (@rel k m))

theorem order (k m : ℕ) : Fintype.card (V k m) = 2*k+m+4 := by
  simp [V]; omega

theorem classify (x : V k m) : x=g k m ∨ x=a k m ∨ x=b k m ∨ x=leaf k m ∨
    (∃ i, x = w k m i) ∨ (∃ i, x = pair k m (i,false)) ∨ (∃ i, x = pair k m (i,true)) := by
  rcases x with i|i|⟨i,t⟩
  · fin_cases i <;> simp [g,a,b,leaf,w_eq,pair_eq]
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_,rfl⟩))))
  · cases t <;> simp [g,a,b,leaf,w_eq,pair_eq]

theorem ng (k m : ℕ) : (G k m).neighborFinset (g k m) =
    insert (leaf k m) (high k m ∪ side k m false) := by
  ext x
  rw [mem_neighborFinset]
  rcases x with i|i|⟨i,t⟩
  · fin_cases i <;> simp [G,rel,g,a,b,leaf,high,side,row_eq]
  · simp [G,rel,g,a,b,leaf,high,side,row_eq,twin]
  · cases t <;> simp [G,rel,g,a,b,leaf,high,side,row_eq,twin]

theorem nh {v : V k m} (hv : v = a k m ∨ v = b k m) :
    (G k m).neighborFinset v = insert (g k m) (W k m ∪ side k m true) := by
  ext x
  rw [mem_neighborFinset]
  rcases hv with rfl|rfl <;> rcases x with i|i|⟨i,t⟩ <;>
    simp [G,rel,g,a,b,W,side,w_eq,row_eq,twin]

theorem nl (k m : ℕ) : (G k m).neighborFinset (leaf k m) = {g k m} := by
  ext x
  rw [mem_neighborFinset]
  rcases x with i|i|⟨i,t⟩
  · simp [G,rel,g,leaf]
  · simp [G,rel,g,leaf,twin]
  · cases t <;> simp [G,rel,g,leaf,twin]

theorem nw (i : Fin m) : (G k m).neighborFinset (w k m i) = high k m := by
  ext x
  rw [mem_neighborFinset]
  rcases x with j|j|p <;> simp [G,rel,twin,w_eq,high,a,b]

theorem ny (i : Fin k) : (G k m).neighborFinset (pair k m (i,false)) =
    {g k m,pair k m (i,true)} := by
  ext x
  rw [mem_neighborFinset]
  rcases x with j|j|⟨j,t⟩
  · simp [G,rel,g,pair_eq]
  · simp [G,rel,g,pair_eq]
  · cases t <;> simp [G,rel,g,pair_eq,eq_comm]

theorem nz (i : Fin k) : (G k m).neighborFinset (pair k m (i,true)) =
    insert (pair k m (i,false)) (high k m) := by
  ext x
  rw [mem_neighborFinset]
  rcases x with j|j|⟨j,t⟩
  · simp [G,rel,a,b,high,pair_eq,twin]
  · simp [G,rel,a,b,high,pair_eq]
  · cases t <;> simp [G,rel,a,b,high,pair_eq,eq_comm]

theorem size_high (k m : ℕ) : (high k m).card = 2 := by simp [high,a,b]
theorem size_w (k m : ℕ) : (W k m).card = m := by simp [W]
theorem size_side (k m : ℕ) (t : Bool) : (side k m t).card = k := by simp [side]

theorem dg (k m : ℕ) : (G k m).degree (g k m) = k+3 := by
  have hd : Disjoint (high k m) (side k m false) := by simp [high,a,b,side,row_eq]
  rw [← card_neighborFinset_eq_degree,ng,
    card_insert_of_notMem (by simp [leaf,high,a,b,side,row_eq]),card_union_of_disjoint hd,
    size_high,size_side]
  omega

theorem dh {v : V k m} (hv : v = a k m ∨ v = b k m) : (G k m).degree v = k+m+1 := by
  have hd : Disjoint (W k m) (side k m true) := by
    simp [Finset.disjoint_left,W,side,row_eq,w_eq]
  rw [← card_neighborFinset_eq_degree,nh hv,card_insert_of_notMem (by simp [g,W,side,w_eq,row_eq]),
    card_union_of_disjoint hd,size_w,size_side]
  omega

theorem dl (k m : ℕ) : (G k m).degree (leaf k m) = 1 := by
  rw [← card_neighborFinset_eq_degree,nl,card_singleton]
theorem dw (i : Fin m) : (G k m).degree (w k m i) = 2 := by
  rw [← card_neighborFinset_eq_degree,nw,size_high]
theorem dy (i : Fin k) : (G k m).degree (pair k m (i,false)) = 2 := by
  rw [← card_neighborFinset_eq_degree,ny]
  simp [g,pair_eq]
theorem dz (i : Fin k) : (G k m).degree (pair k m (i,true)) = 3 := by
  rw [← card_neighborFinset_eq_degree,nz,card_insert_of_notMem (by simp [pair_eq,high,a,b]),size_high]


theorem da (k m : ℕ) : (G k m).degree (a k m) = k+m+1 := dh (Or.inl rfl)
theorem db (k m : ℕ) : (G k m).degree (b k m) = k+m+1 := dh (Or.inr rfl)

theorem minimum (k m : ℕ) : (G k m).minDegree = 1 := by
  apply le_antisymm (((G k m).minDegree_le_degree (leaf k m)).trans (dl _ _).le)
  apply (G k m).le_minDegree_of_forall_le_degree
  intro x
  rcases classify x with rfl|rfl|rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩ <;>
    simp only [dg,da,db,dl,dw,dy,dz] <;> omega

theorem maximum (hm : 3 ≤ m) : (G k m).maxDegree = k+m+1 := by
  apply le_antisymm _ ((da k m).ge.trans ((G k m).degree_le_maxDegree _))
  apply (G k m).maxDegree_le_of_forall_degree_le
  intro x
  rcases classify x with rfl|rfl|rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩ <;>
    simp only [dg,da,db,dl,dw,dy,dz] <;> omega

theorem low_set (hm : 3 ≤ m) : minLayer (G k m) = {leaf k m} := by
  ext x
  simp only [minLayer,mem_filter,mem_univ,true_and,minimum,mem_singleton]
  rcases classify x with rfl|rfl|rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩ <;>
    simp only [dg,da,db,dl,dw,dy,dz] <;>
    simp [g,a,b,leaf,w_eq,pair_eq] <;> omega

theorem high_set (hm : 3 ≤ m) : maxLayer (G k m) = high k m := by
  ext x
  simp only [maxLayer,mem_filter,mem_univ,true_and,maximum hm]
  rcases classify x with rfl|rfl|rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩ <;>
    simp only [dg,da,db,dl,dw,dy,dz] <;>
    simp [high,g,a,b,leaf,w_eq,pair_eq] <;> omega

theorem isolates (hm : 3 ≤ m) : (I (G k m)).card = 1 := by
  simp [I,low_set hm,filter_singleton]

theorem twins (x : V k m) : (G k m).Adj x (a k m) ↔ (G k m).Adj x (b k m) := by
  rw [adj_comm,← mem_neighborFinset,adj_comm,← mem_neighborFinset,
    nh (Or.inl rfl),nh (Or.inr rfl)]

theorem exceptional (hm : 3 ≤ m) : (X (G k m)).card = 0 := by
  rw [X,high_set hm]
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  have hh := (mem_filter.mp hx).2
  by_cases ha : (G k m).Adj x (a k m)
  · have hb := (twins x).mp ha
    have hh2 : 1 < ((high k m).filter ((G k m).Adj x)).card := by
      apply one_lt_card_iff.mpr
      exact ⟨_,_,mem_filter.mpr ⟨by simp [high],ha⟩,
        mem_filter.mpr ⟨by simp [high],hb⟩,by simp [a,b]⟩
    exact (ne_of_gt hh2) hh
  · have hb := mt (twins x).mpr ha
    have hz : ((high k m).filter ((G k m).Adj x)).card = 0 := by
      apply card_filter_eq_zero_iff.mpr
      intro y hy
      simp only [high,mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact ha
      · exact hb
    omega

theorem td (k m : ℕ) : (G k m).IsTotalNDominatingSet 2 {g k m,a k m} := by
  constructor
  · intro v
    have hg : g k m ∈ (({g k m,a k m} : Finset (V k m)) : Set (V k m)) := by simp
    have ha : a k m ∈ (({g k m,a k m} : Finset (V k m)) : Set (V k m)) := by simp
    rcases classify v with rfl|rfl|rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
    · exact ⟨_,ha,Or.inl ⟨rfl,by decide⟩⟩
    · exact ⟨_,hg,Or.inr ⟨rfl,by decide⟩⟩
    · exact ⟨_,hg,Or.inr ⟨rfl,by decide⟩⟩
    · exact ⟨_,hg,Or.inr ⟨rfl,by decide⟩⟩
    · exact ⟨_,ha,Or.inl rfl⟩
    · exact ⟨_,hg,rfl⟩
    · exact ⟨_,ha,Or.inl rfl⟩
  · simp [a,g]

theorem connected (k m : ℕ) : (G k m).Connected := by
  have reach : ∀ x, (G k m).Reachable (g k m) x := by
    intro x
    obtain ⟨y,hy,hxy⟩ := (td k m).isTotalDominating x
    change y ∈ ({g k m,a k m} : Finset (V k m)) at hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl
    · exact hxy.symm.reachable
    · exact (show (G k m).Adj (g k m) (a k m) from
        Or.inl ⟨rfl,by decide⟩).reachable.trans hxy.symm.reachable
  exact (connected_iff (G k m)).mpr ⟨fun x y => (reach x).symm.trans (reach y),inferInstance⟩

theorem total (k m : ℕ) : (G k m).totalDominationNumber = 2 := by
  have : Nontrivial (V k m) := Fintype.one_lt_card_iff_nontrivial.mp (by rw [order]; omega)
  obtain ⟨D,_,he,hd⟩ := total_min (G k m) (connected k m)
  exact le_antisymm (Nat.sInf_le ⟨_,td k m⟩) (he ▸ hd)


theorem nf (D : Finset (V k m)) (x : V k m) :
    D.filter ((G k m).Adj x) = D ∩ (G k m).neighborFinset x := by
  ext y
  simp only [mem_filter,mem_inter,mem_neighborFinset]

theorem force_leaf {D : Finset (V k m)} (hd : (G k m).IsKDominating 2 D) :
    leaf k m ∈ D := by
  by_contra hn
  have hc := hd _ hn
  rw [nf,nl] at hc
  have hm := hc.trans (card_le_card inter_subset_right)
  rw [card_singleton] at hm
  omega

theorem force_pair {D : Finset (V k m)} (hd : (G k m).IsKDominating 2 D) (i : Fin k) :
    ∃ t, pair k m (i,t) ∈ D := by
  by_cases h : pair k m (i,false) ∈ D
  · exact ⟨false,h⟩
  · refine ⟨true,?_⟩
    by_contra hn
    have hc := hd _ h
    rw [nf,ny] at hc
    have hs : D ∩ {g k m,pair k m (i,true)} ⊆ {g k m} := by
      intro x hx
      obtain ⟨hx,hy⟩ := mem_inter.mp hx
      rcases mem_insert.mp hy with rfl|hy
      · exact mem_singleton_self _
      · rw [mem_singleton.mp hy] at hx
        contradiction
    have := hc.trans (card_le_card hs)
    rw [card_singleton] at this
    omega

theorem lower_pair {D : Finset (V k m)} (hd : (G k m).IsKDominating 2 D) :
    k ≤ (D ∩ pairs k m).card := by
  choose pick hp using force_pair hd
  let emb : Fin k ↪ V k m :=
    ⟨fun i => pair k m (i,pick i),fun _ _ e => (Prod.mk.inj ((pair k m).injective e)).1⟩
  have hs : univ.map emb ⊆ D ∩ pairs k m := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    exact mem_inter.mpr ⟨hp i,mem_map.mpr ⟨(i,pick i),mem_univ _,rfl⟩⟩
  simpa only [card_map,card_univ,Fintype.card_fin] using card_le_card hs

theorem lower_core {D : Finset (V k m)} (hd : (G k m).IsKDominating 2 D) (hm : 3 ≤ m) :
    3 ≤ (D \ pairs k m).card := by
  by_cases hf : W k m ⊆ D
  · have hs : W k m ⊆ D \ pairs k m := by
      intro x hx
      refine mem_sdiff.mpr ⟨hf hx,?_⟩
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      simp [w_eq,pairs,pair_eq]
    have := card_le_card hs
    rw [size_w] at this
    omega
  · obtain ⟨x,hx,hn⟩ := not_subset.mp hf
    obtain ⟨i,_,rfl⟩ := mem_map.mp hx
    have hc := hd _ hn
    rw [nf,nw] at hc
    have he : leaf k m ∉ D ∩ high k m := by simp [leaf,high,a,b]
    have hs : insert (leaf k m) (D ∩ high k m) ⊆ D \ pairs k m := by
      intro y hy
      rcases mem_insert.mp hy with rfl|hy
      · exact mem_sdiff.mpr ⟨force_leaf hd,by simp [leaf,pairs,pair_eq]⟩
      · obtain ⟨hd',hh⟩ := mem_inter.mp hy
        refine mem_sdiff.mpr ⟨hd',?_⟩
        simp only [high,mem_insert,mem_singleton] at hh
        rcases hh with rfl|rfl <;> simp [a,b,pairs,pair_eq]
    have := card_le_card hs
    rw [card_insert_of_notMem he] at this
    omega

def chosen (k m : ℕ) := insert (leaf k m) (high k m ∪ side k m false)

theorem gamma_witness (k m : ℕ) : (G k m).IsKDominating 2 (chosen k m) := by
  intro v hv
  have hsub : high k m ⊆ chosen k m := subset_union_left.trans (subset_insert _ _)
  have via (ha : (G k m).Adj v (a k m)) : 2 ≤ ((chosen k m).filter ((G k m).Adj v)).card := by
    have hb := (twins v).mp ha
    apply one_lt_card_iff.mpr
    exact ⟨_,_,mem_filter.mpr ⟨hsub (by simp [high]),ha⟩,
      mem_filter.mpr ⟨hsub (by simp [high]),hb⟩,by simp [a,b]⟩
  rcases classify v with rfl|rfl|rfl|rfl|⟨i,rfl⟩|⟨i,rfl⟩|⟨i,rfl⟩
  · exact via (Or.inl ⟨rfl,by decide⟩)
  · exact (hv (hsub (by simp [high]))).elim
  · exact (hv (hsub (by simp [high]))).elim
  · exact (hv (mem_insert_self _ _)).elim
  · exact via (Or.inl rfl)
  · exact (hv (mem_insert_of_mem (mem_union_right _ (mem_map.mpr ⟨i,mem_univ _,rfl⟩)))).elim
  · exact via (Or.inl rfl)

theorem gamma (hm : 3 ≤ m) : (G k m).kDominationNumber 2 = k+3 := by
  apply le_antisymm
  · refine ((G k m).kDominationNumber_le_of_isKDominating (gamma_witness k m)).trans ?_
    rw [chosen,← ng,card_neighborFinset_eq_degree,dg]
  · have hex : {n | ∃ D : Finset (V k m), (G k m).IsKDominating 2 D ∧ D.card = n}.Nonempty :=
      ⟨_,_,gamma_witness k m,rfl⟩
    obtain ⟨D,hd,he⟩ := Nat.sInf_mem hex
    unfold kDominationNumber
    rw [← he,← card_sdiff_add_card_inter D (pairs k m)]
    have := lower_core hd hm
    have := lower_pair hd
    omega


theorem parameters (hm : 3 ≤ m) : (G k m).Connected ∧ Fintype.card (V k m) = 2*k+m+4 ∧
    (G k m).minDegree = 1 ∧ (G k m).maxDegree = k+m+1 ∧
    (I (G k m)).card = 1 ∧ (X (G k m)).card = 0 ∧
    (G k m).totalDominationNumber = 2 ∧ (G k m).kDominationNumber 2 = k+3 :=
  ⟨connected k m,order k m,minimum k m,maximum hm,isolates hm,exceptional hm,total k m,gamma hm⟩

theorem right (hm : 3 ≤ m) : rhs (G k m) = 6 := by
  rw [rhs,isolates hm,exceptional hm,total]

theorem prescribed_gap (t : ℕ) : (G (t+3) 3).Connected ∧
    Fintype.card (V (t+3) 3) = 2*t+13 ∧
    (G (t+3) 3).kDominationNumber 2 = rhs (G (t+3) 3) + t := by
  refine ⟨connected _ _,by rw [order];omega,?_⟩
  rw [right (by decide),gamma (by decide)]
  omega

theorem all_orders {n : ℕ} (hn : 13 ≤ n) :
    ∃ k m, Fintype.card (V k m) = n ∧ (G k m).Connected ∧
      (G k m).kDominationNumber 2 = rhs (G k m) + (n-13)/2 := by
  let t := (n-13)/2
  let r := (n-13)%2
  have hm : 3 ≤ r+3 := by omega
  refine ⟨t+3,r+3,?_,connected _ _,?_⟩
  · rw [order]
    unfold t r
    omega
  · rw [right hm,gamma hm]
    unfold t
    omega

theorem sharp_coefficient (r s : ℕ) (hr : 2*r < s) :
    ∃ k, (G k 3).Connected ∧ 2 < Fintype.card (V k 3) ∧
      r * Fintype.card (V k 3) + s * rhs (G k 3) < s * (G k 3).kDominationNumber 2 := by
  let t := 13*r+1
  obtain ⟨hc,hn,hg⟩ := prescribed_gap t
  refine ⟨t+3,hc,by omega,?_⟩
  rw [hn,hg,Nat.mul_add s,add_comm (s * rhs _),Nat.add_lt_add_iff_right]
  calc
    r * (2*t+13) = 2*r*t+13*r := by ring
    _ < 2*r*t+t := by unfold t; omega
    _ = (2*r+1)*t := by ring
    _ ≤ s*t := Nat.mul_le_mul_right _ hr

#print axioms parameters
#print axioms prescribed_gap
#print axioms all_orders
#print axioms sharp_coefficient

end Linear402
