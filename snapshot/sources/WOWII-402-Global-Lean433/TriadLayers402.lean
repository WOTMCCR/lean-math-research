import Triad402

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3500000
namespace Triad402
open Finset SimpleGraph Upper402 V
open Square402 (fibre)
variable {r k l : ℕ}
variable (f : Fin k → Fin r) (g : Fin l → Fin r) (j : Bool → Fin k) (v : Bool → Fin r)

def mate (v : Bool → Fin r) (u : Fin r) : V r k l :=
  if u = v true then hub (v false) else if u = v false then hub (v true) else sky

theorem du_le (u : Fin r) : (G f g j v).degree (hub u) ≤
    3 + ((fibre f u).card + 2*(fibre g u).card) := by
  let P : Finset (V r k l) := {peak true,peak false,mate v u}
  have cover : (G f g j v).neighborFinset (hub u) ⊆
      P ∪ ((fibre f u).image core ∪
      ((fibre g u) ×ˢ (univ : Finset Bool)).image (fun p => leafPair p.1 p.2)) := by
    intro x hx
    rw [mem_neighborFinset] at hx
    cases x with
    | sky =>
      change u ≠ v true ∧ u ≠ v false at hx
      exact mem_union_left _ (by simp [P,mate,hx])
    | hub w =>
      change u ≠ w ∧ (u = v true ∧ w = v false ∨ u = v false ∧ w = v true) at hx
      apply mem_union_left
      rcases hx with ⟨h,⟨e,rfl⟩|⟨e,rfl⟩⟩ <;> simp [P,mate,e]
      exact Eq.symm
    | peak a => cases a <;> exact mem_union_left _ (by simp [P])
    | core i =>
      exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨i,mem_filter.mpr
        ⟨mem_univ _,(show u=f i from hx).symm⟩,rfl⟩))
    | leafPair i b =>
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(i,b),
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(show u=g i from hx).symm⟩,mem_univ _⟩,rfl⟩))
    | _ => simp [G,rel] at hx
  have hp : P.card ≤ 3 := (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) _)
  rw [←card_neighborFinset_eq_degree]
  refine ((card_le_card cover).trans (card_union_le _ _)).trans (Nat.add_le_add hp
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le (card_image_le.trans ?_))))
  rw [card_product,card_univ,Fintype.card_bool,Nat.mul_comm]

theorem du_gt (u : Fin r) (hg : Function.Surjective g) : 2 < (G f g j v).degree (hub u) := by
  obtain ⟨i,rfl⟩ := hg u
  have sub : {peak true,peak false,leafPair i false} ⊆ (G f g j v).neighborFinset (hub (g i)) := by
    intro x hx
    rw [mem_neighborFinset]
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp [G,rel]
  have h := card_le_card sub
  rw [card_neighborFinset_eq_degree] at h
  change 3 ≤ _
  simpa using h

theorem touches (j : Bool → Fin k) (hj : Function.Injective j) (i : Fin k) : ∃ a, i ≠ j (!a) := by
  by_cases e : i = j true
  · exact ⟨true,e ▸ hj.ne (by decide)⟩
  · exact ⟨false,e⟩

theorem ds (hj : Function.Injective j) (i : Fin k) (b : Bool) :
    2 < (G f g j v).degree (side i b) ∧ (G f g j v).degree (side i b) ≤ 6 := by
  obtain ⟨a,ha⟩ := touches j hj i
  have sub : {sky,peak a,core i} ⊆ (G f g j v).neighborFinset (side i b) := by
    intro x hx
    rw [mem_neighborFinset]
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl <;> simp [G,rel,ha]
  have cover : (G f g j v).neighborFinset (side i b) ⊆
      {sky,peak true,peak false,gift true,gift false,core i} := by
    intro x hx
    rw [mem_neighborFinset] at hx
    cases x with
    | peak t => cases t <;> simp
    | gift t => cases t <;> simp
    | _ => simp_all [G,rel]
  rw [←card_neighborFinset_eq_degree]
  exact ⟨by change 3 ≤ _;simpa using card_le_card sub, by simpa using card_le_card cover⟩

theorem minimum (hr : 5 ≤ r) (hj : Function.Injective j) (hv : Function.Injective v)
    (hg : Function.Surjective g) : (G f g j v).minDegree = 2 := by
  obtain ⟨i,_⟩ := hg ⟨0,by omega⟩
  apply le_antisymm (((G f g j v).minDegree_le_degree (leafPair i true)).trans (dl _ _ _ _ _ _).le)
  apply (G f g j v).le_minDegree_of_forall_le_degree
  intro x
  cases x with
  | hub u => exact (du_gt f g j v u hg).le
  | side i t => exact (ds f g j v hj i t).1.le
  | _ => simp only [dp,dc,dg,dk f g j v hv,dl]; omega

theorem low (hr : 5 ≤ r) (hj : Function.Injective j) (hv : Function.Injective v)
    (hg : Function.Surjective g) : (I (G f g j v)).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx,hout⟩ := mem_filter.mp hx
  have d := (mem_filter.mp hx).2
  rw [minimum f g j v hr hj hv hg] at d
  cases x with
  | hub u => exact (du_gt f g j v u hg).ne d.symm
  | side i t => exact (ds f g j v hj i t).1.ne d.symm
  | leafPair m t =>
    apply hout (leafPair m (!t))
    · exact mem_filter.mpr ⟨mem_univ _,(dl _ _ _ _ _ _).trans (minimum _ _ _ _ hr hj hv hg).symm⟩
    · cases t <;> simp [G,rel]
  | _ => simp only [dp,dc,dg,dk f g j v hv] at d; omega

theorem high (hr : 5 ≤ r) (hj : Function.Injective j) (hv : Function.Injective v)
    (hc : Booster402.Capacity f g) : maxLayer (G f g j v) = H r k l := by
  have nonpeak (x : V r k l) (hx : x ∉ H r k l) : (G f g j v).degree x < r+2*k+2 := by
    cases x with
    | peak t => cases t <;> simp [H] at hx
    | sky => simp [H] at hx
    | hub u => have := du_le f g j v u;have := hc u;omega
    | side i b => have := (ds f g j v hj i b).2;omega
    | _ => simp only [dg,dl,dc]; omega
  have peakdeg (x : V r k l) (hx : x ∈ H r k l) : (G f g j v).degree x = r+2*k+2 := by
    simp only [H,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact dk _ _ _ _ hv
    · rw [dp]
    · rw [dp]
  have hm : (G f g j v).maxDegree = r+2*k+2 := by
    apply le_antisymm _ ((dp f g j v true).ge.trans ((G f g j v).degree_le_maxDegree _))
    apply (G f g j v).maxDegree_le_of_forall_degree_le
    intro x
    by_cases h : x ∈ H r k l
    · exact (peakdeg x h).le
    · exact (nonpeak x h).le
  ext x
  simp only [maxLayer,mem_filter,mem_univ,true_and,hm]
  exact ⟨fun e => Classical.byContradiction (fun h => (nonpeak x h).ne e),peakdeg x⟩

theorem exceptional (hr : 5 ≤ r) (hj : Function.Injective j) (hv : Function.Injective v)
    (hc : Booster402.Capacity f g) : (X (G f g j v)).card = 0 := by
  rw [X,high f g j v hr hj hv hc]
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  have e := (mem_filter.mp hx).2
  have two (a b : V r k l) (ha : a ∈ H r k l) (hb : b ∈ H r k l) (hne : a ≠ b)
      (hxa : (G f g j v).Adj x a) (hxb : (G f g j v).Adj x b) : False := by
    have h : 1 < ((H r k l).filter ((G f g j v).Adj x)).card := one_lt_card_iff.mpr
      ⟨a,b,mem_filter.mpr ⟨ha,hxa⟩,mem_filter.mpr ⟨hb,hxb⟩,hne⟩
    omega
  have pk (t : Bool) : peak t ∈ H r k l := by cases t <;> simp [H]
  cases x with
  | sky | hub _ => exact two _ _ (pk true) (pk false) (by simp) True.intro True.intro
  | peak t => exact two _ _ (mem_insert_self _ _) (pk (!t)) (by simp) True.intro (by change t ≠ !t; cases t <;> decide)
  | gift t => exact two _ _ (mem_insert_self _ _) (pk t) (by simp) True.intro rfl
  | side i b =>
    obtain ⟨a,ha⟩ := touches j hj i
    exact two _ _ (mem_insert_self _ _) (pk a) (by simp) True.intro (.inl ha)
  | _ =>
    obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_eq Nat.zero_lt_one e.symm)
    obtain ⟨hy,hxy⟩ := mem_filter.mp hy
    simp only [H,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl <;> simp [G,rel] at hxy

#print axioms minimum
#print axioms low
#print axioms high
#print axioms exceptional
end Triad402
