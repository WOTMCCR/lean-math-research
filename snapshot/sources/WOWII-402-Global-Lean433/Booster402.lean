import SquareExact402

/-! One extra vertex tightens the additive gap. It meets both peaks and a
single distinguished side. Its asymmetric placement is crucial: selecting
one peak forces a second unit of cost from the distinguished block or the
new vertex, whereas omitting both peaks forces both unmarked sides. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2600000

namespace Booster402
open Finset SimpleGraph Upper402 Square402 Square402.V
variable {r k l : ℕ} (f : Fin k → Fin r) (g : Fin l → Fin r) (i : Fin k)

abbrev W (r k l : ℕ) := Option (V r k l)

def special (r l : ℕ) (i : Fin k) : Finset (V r k l) :=
  {peak true,peak false,side i false}

def rel : W r k l → W r k l → Prop
  | none,none => False
  | none,some x | some x,none => x ∈ special r l i
  | some x,some y => (Square402.G f g).Adj x y

instance : DecidableRel (rel f g i) := by
  intro x y
  cases x <;> cases y <;> unfold rel <;> infer_instance

def graph : SimpleGraph (W r k l) where
  Adj := rel f g i
  symm := by
    constructor
    intro x y
    cases x <;> cases y <;> simp only [rel,imp_self]; exact fun h => h.symm
  loopless := by
    constructor
    intro x
    cases x <;> simp [rel]

instance : DecidableRel (graph f g i).Adj := inferInstanceAs (DecidableRel (rel f g i))
def up : V r k l ↪ W r k l := ⟨some,fun _ _ h => Option.some.inj h⟩
theorem map_up (x : V r k l) : up x = some x := rfl

theorem order (r k l : ℕ) : Fintype.card (W r k l) = r+3*k+2*l+3 := by
  rw [Fintype.card_option,Square402.order]

theorem old (x : V r k l) :
    (graph f g i).neighborFinset (some x) =
      if x ∈ special r l i then insert none (((Square402.G f g).neighborFinset x).map up)
      else ((Square402.G f g).neighborFinset x).map up := by
  ext y
  rw [mem_neighborFinset]
  split <;> cases y <;> simp_all [graph,rel,map_up]

theorem deg (x : V r k l) :
    (graph f g i).degree (some x) = (Square402.G f g).degree x +
      if x ∈ special r l i then 1 else 0 := by
  rw [←card_neighborFinset_eq_degree,old]
  split
  · rw [card_insert_of_notMem (by simp [map_up]),card_map,card_neighborFinset_eq_degree]
  · rw [card_map,card_neighborFinset_eq_degree,Nat.add_zero]

theorem fresh :
    (graph f g i).neighborFinset none = (special r l i).map up := by
  ext y
  rw [mem_neighborFinset]
  cases y <;> simp [graph,rel,map_up]

theorem dnew : (graph f g i).degree none = 3 := by
  rw [←card_neighborFinset_eq_degree,fresh,card_map]
  simp [special]

theorem dpeak (t : Bool) : (graph f g i).degree (some (peak t)) = r+2*k+1 := by
  rw [deg,dp]
  cases t <;> simp [special]

theorem dlow (j : Fin l) (t : Bool) : (graph f g i).degree (some (leafPair j t)) = 2 := by
  rw [deg,dl]
  simp [special]

theorem dhub (u : Fin r) :
    (graph f g i).degree (some (hub u)) = (Square402.G f g).degree (hub u) := by
  rw [deg]
  simp [special]

def Capacity : Prop :=
  ∀ u : Fin r, 2 + ((fibre f u).card + 2 * (fibre g u).card) ≤ r + 2*k

theorem minimum (hr : 5 ≤ r) (hg : Function.Surjective g) : (graph f g i).minDegree = 2 := by
  obtain ⟨j,_⟩ := hg ⟨0,by omega⟩
  apply le_antisymm (((graph f g i).minDegree_le_degree (some (leafPair j true))).trans
    (dlow _ _ _ _ _).le)
  apply (graph f g i).le_minDegree_of_forall_le_degree
  intro x
  cases x with
  | none => rw [dnew];omega
  | some x =>
    rw [deg]
    have e := (Square402.G f g).minDegree_le_degree x
    rw [Square402.minimum f g (by omega) hg] at e
    omega

theorem low (hr : 5 ≤ r) (hg : Function.Surjective g) :
    (I (graph f g i)).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx,hout⟩ := mem_filter.mp hx
  have d := (mem_filter.mp hx).2
  rw [minimum f g i hr hg] at d
  cases x with
  | none => rw [dnew] at d;omega
  | some x =>
    cases x with
    | hub u => rw [dhub] at d;exact (du_gt f g u hg).ne d.symm
    | leafPair j t =>
      apply hout (some (leafPair j (!t)))
      · exact mem_filter.mpr ⟨mem_univ _,(dlow _ _ _ _ _).trans (minimum _ _ _ hr hg).symm⟩
      · cases t <;> simp [graph,rel,Square402.G,Square402.rel]
    | peak t => rw [dpeak] at d;omega
    | core j => rw [deg,dc] at d;omega
    | side j t => rw [deg,ds] at d;omega

def highSet (r k l : ℕ) : Finset (W r k l) := {some (peak true),some (peak false)}

theorem high (hr : 5 ≤ r) (hc : Capacity f g) :
    maxLayer (graph f g i) = highSet r k l := by
  have nonpeak (x : W r k l) (hx : x ∉ highSet r k l) :
      (graph f g i).degree x < r+2*k+1 := by
    cases x with
    | none => rw [dnew];omega
    | some x =>
      cases x with
      | peak t => cases t <;> simp [highSet] at hx
      | hub u => rw [dhub];exact Nat.lt_succ_of_le ((du_le f g u).trans (hc u))
      | core j => rw [deg,dc];split <;> omega
      | side j t => rw [deg,ds];split <;> omega
      | leafPair j t => rw [dlow];omega
  have peakdeg (x : W r k l) (hx : x ∈ highSet r k l) :
      (graph f g i).degree x = r+2*k+1 := by
    simp only [highSet,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> rw [dpeak]
  have hm : (graph f g i).maxDegree = r+2*k+1 := by
    apply le_antisymm _ ((dpeak f g i true).ge.trans ((graph f g i).degree_le_maxDegree _))
    apply (graph f g i).maxDegree_le_of_forall_degree_le
    intro x
    by_cases h : x ∈ highSet r k l
    · exact (peakdeg x h).le
    · exact (nonpeak x h).le
  ext x
  simp only [maxLayer,mem_filter,mem_univ,true_and,hm]
  exact ⟨fun e => Classical.byContradiction (fun h => (nonpeak x h).ne e),peakdeg x⟩

theorem exceptional (hr : 5 ≤ r) (hc : Capacity f g) :
    (X (graph f g i)).card = 0 := by
  rw [X,high f g i hr hc]
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  have e := (mem_filter.mp hx).2
  rw [highSet,filter_insert,filter_singleton] at e
  cases x with
  | none => simp [graph,rel,special] at e
  | some x => cases x <;> simp [graph,rel,Square402.G,Square402.rel] at e

theorem total_set (hr : 5 ≤ r) : (graph f g i).IsTotalNDominatingSet (r+1)
    ((insert (peak false) (U r k l)).map up) := by
  have orig := Square402.total_set f g (by omega)
  constructor
  · intro x
    cases x with
    | none =>
      refine ⟨_,mem_map.mpr ⟨peak false,mem_insert_self _ _,rfl⟩,?_⟩
      simp [map_up,graph,rel,special]
    | some x =>
      obtain ⟨y,hy,hxy⟩ := orig.isTotalDominating x
      exact ⟨_,mem_map.mpr ⟨y,hy,rfl⟩,hxy⟩
  · rw [card_map,orig.card_eq]

theorem connected (hr : 5 ≤ r) : (graph f g i).Connected := by
  have reach : ∀ x, (graph f g i).Reachable (some (peak false)) x := by
    intro x
    obtain ⟨y,hy,hxy⟩ := (total_set f g i hr).isTotalDominating x
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    rcases mem_insert.mp hz with rfl|hu
    · exact hxy.symm.reachable
    · obtain ⟨u,_,rfl⟩ := mem_image.mp hu
      exact (show (graph f g i).Adj (some (peak false)) (up (hub u)) from
        True.intro).reachable.trans hxy.symm.reachable
  exact (connected_iff (graph f g i)).mpr ⟨fun x y => (reach x).symm.trans (reach y),inferInstance⟩

#print axioms minimum
#print axioms low
#print axioms exceptional
#print axioms connected

def spare (D : Finset (W r k l)) : W r k l → Prop
  | none => True
  | some (peak _) => True
  | some (side j false) => some (core j) ∈ D ∨ some (side j true) ∈ D
  | _ => False

instance (D : Finset (W r k l)) : DecidablePred (spare D) := by
  intro x
  cases x with
  | none => unfold spare;infer_instance
  | some x =>
    cases x with
    | side j t => cases t <;> unfold spare <;> infer_instance
    | _ => unfold spare;infer_instance

def budget (D : Finset (W r k l)) := D.filter (spare D)

variable {D : Finset (W r k l)} (hd : (graph f g i).IsKDominating 2 D)

include hd in
theorem side_force (j : Fin k) (t : Bool) (h : j ≠ i ∨ t = true)
    (hn : some (side j t) ∉ D) (b : Bool) (hp : some (peak b) ∉ D) :
    some (core j) ∈ D ∧ some (peak (!b)) ∈ D := by
  have sub : D.filter ((graph f g i).Adj (some (side j t))) ⊆
      {some (core j),some (peak (!b))} := by
    intro x hx
    obtain ⟨hx,hxy⟩ := mem_filter.mp hx
    rw [←mem_neighborFinset,old,if_neg (by simp [special];rcases h with h|h <;> simp [h]),ns] at hxy
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hxy
    rcases mem_insert.mp hy with rfl|hy
    · exact mem_insert_self _ _
    simp only [H,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl <;> cases b
    · exact mem_insert_of_mem (mem_singleton_self _)
    · exact False.elim (hp hx)
    · exact False.elim (hp hx)
    · exact mem_insert_of_mem (mem_singleton_self _)
  have eq := eq_of_subset_of_card_le sub ((show
      ({some (core j),some (peak (!b))} : Finset (W r k l)).card ≤ 2 by simp).trans (hd _ hn))
  have hs := filter_subset ((graph f g i).Adj (some (side j t))) D
  rw [eq] at hs
  exact ⟨hs (mem_insert_self _ _),hs (mem_insert_of_mem (mem_singleton_self _))⟩

include hd in
theorem new_force (hn : none ∉ D) (b : Bool) (hp : some (peak b) ∉ D) :
    some (side i false) ∈ D ∧ some (peak (!b)) ∈ D := by
  have sub : D.filter ((graph f g i).Adj none) ⊆
      {some (side i false),some (peak (!b))} := by
    intro x hx
    obtain ⟨hx,hxy⟩ := mem_filter.mp hx
    rw [←mem_neighborFinset,fresh] at hxy
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hxy
    simp only [special,mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · cases b
      · exact mem_insert_of_mem (mem_singleton_self _)
      · exact False.elim (hp hx)
    · cases b
      · exact False.elim (hp hx)
      · exact mem_insert_of_mem (mem_singleton_self _)
    · exact mem_insert_self _ _
  have eq := eq_of_subset_of_card_le sub ((show
      ({some (side i false),some (peak (!b))} : Finset (W r k l)).card ≤ 2 by simp).trans (hd _ hn))
  have hs := filter_subset ((graph f g i).Adj none) D
  rw [eq] at hs
  exact ⟨hs (mem_insert_self _ _),hs (mem_insert_of_mem (mem_singleton_self _))⟩

include hd in
theorem saved (hk : 2 ≤ k) : 2 ≤ (budget D).card := by
  have usePeak (b : Bool) (h : some (peak b) ∈ D) : some (peak b) ∈ budget D :=
    mem_filter.mpr ⟨h,True.intro⟩
  have useSide (j : Fin k) (h : some (side j false) ∈ D)
      (e : some (core j) ∈ D ∨ some (side j true) ∈ D) :
      some (side j false) ∈ budget D := mem_filter.mpr ⟨h,e⟩
  apply one_lt_card_iff.mpr
  by_cases all : ∀ b, some (peak b) ∈ D
  · exact ⟨_,_,usePeak true (all _),usePeak false (all _),by simp⟩
  push Not at all
  obtain ⟨b,hp⟩ := all
  by_cases hn : none ∈ D
  · have bn : none ∈ budget D := mem_filter.mpr ⟨hn,True.intro⟩
    by_cases h : some (peak (!b)) ∈ D
    · exact ⟨_,_,bn,usePeak _ h,by simp⟩
    have pick : ∃ j : Fin k, j ≠ i := by
      by_cases e : i.val = 0
      · exact ⟨⟨1,hk⟩,fun h => by have := congrArg Fin.val h;simp [e] at this⟩
      · exact ⟨⟨0,by omega⟩,fun h => e (congrArg Fin.val h.symm)⟩
    obtain ⟨j,hj⟩ := pick
    have both (t : Bool) : some (side j t) ∈ D := by
      by_contra e
      exact h (side_force f g i hd j t (.inl hj) e b hp).2
    exact ⟨_,_,bn,useSide j (both false) (.inr (both true)),by simp⟩
  obtain ⟨hside,hpeak⟩ := new_force f g i hd hn b hp
  have other : some (core i) ∈ D ∨ some (side i true) ∈ D := by
    by_cases h : some (side i true) ∈ D
    · exact .inr h
    exact .inl (side_force f g i hd i true (.inr rfl) h b hp).1
  exact ⟨_,_,usePeak _ hpeak,useSide i hside other,by simp⟩

include hd in
theorem pairs (j : Fin l) (t : Bool) (hn : some (leafPair j t) ∉ D) :
    some (hub (g j)) ∈ D ∧ some (leafPair j (!t)) ∈ D := by
  have sub : D.filter ((graph f g i).Adj (some (leafPair j t))) ⊆
      (graph f g i).neighborFinset (some (leafPair j t)) :=
    fun _ h => (mem_neighborFinset _ _ _).mpr (mem_filter.mp h).2
  have eq := eq_of_subset_of_card_le sub
    (by rw [card_neighborFinset_eq_degree,dlow];exact hd _ hn)
  rw [old,if_neg (by simp [special]),nl] at eq
  have hs := filter_subset ((graph f g i).Adj (some (leafPair j t))) D
  rw [eq] at hs
  exact ⟨hs (mem_map.mpr ⟨_,mem_insert_self _ _,rfl⟩),
    hs (mem_map.mpr ⟨_,mem_insert_of_mem (mem_singleton_self _),rfl⟩)⟩

include hd in
theorem triples (j : Fin k) :
    some (core j) ∈ D ∨ some (side j true) ∈ D ∨ some (side j false) ∈ D := by
  by_contra! bad
  have sub : D.filter ((graph f g i).Adj (some (core j))) ⊆ {some (hub (f j))} := by
    intro x hx
    obtain ⟨hx,hxy⟩ := mem_filter.mp hx
    rw [←mem_neighborFinset,old,if_neg (by simp [special]),nc] at hxy
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hxy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl|rfl
    · exact mem_singleton_self _
    · exact False.elim (bad.2.2 hx)
    · exact False.elim (bad.2.1 hx)
  have e := (hd _ bad.1).trans (card_le_card sub)
  rw [card_singleton] at e
  omega

def tag (u : Fin r) (D : Finset (W r k l)) : W r k l → Fin r ⊕ Fin k ⊕ Fin l
  | none | some (peak _) => .inl u
  | some (hub v) => .inl v
  | some (core j) | some (side j _) => .inr (.inl j)
  | some (leafPair j false) => if some (hub (g j)) ∈ D then .inr (.inr j) else .inl (g j)
  | some (leafPair j true) => .inr (.inr j)

theorem lower (hr : 5 ≤ r) (hk : 2 ≤ k) (hg : Function.Surjective g) :
    r+k+l+2 ≤ (graph f g i).kDominationNumber 2 := by
  let costs : Set ℕ := {n | ∃ D : Finset (W r k l), (graph f g i).IsKDominating 2 D ∧ D.card = n}
  have hex : costs.Nonempty := ⟨_,univ,by simp [IsKDominating],rfl⟩
  obtain ⟨D,hD,he⟩ := Nat.sInf_mem hex
  let u : Fin r := ⟨0,by omega⟩
  let R := D \ budget D
  have mem (x : W r k l) (hx : x ∈ D) (h : ¬ spare D x) : x ∈ R :=
    mem_sdiff.mpr ⟨hx,fun e => h (mem_filter.mp e).2⟩
  have all : univ ⊆ R.image (tag g u D) := by
    rintro (v|j|b) _
    · by_cases hv : some (hub v) ∈ D
      · exact mem_image.mpr ⟨_,mem _ hv (by simp [spare]),rfl⟩
      obtain ⟨j,rfl⟩ := hg v
      have hj : some (leafPair j false) ∈ D := by
        by_contra hn
        exact hv (pairs f g i hD j false hn).1
      exact mem_image.mpr ⟨_,mem _ hj (by simp [spare]),by simp [tag,hv]⟩
    · by_cases c : some (core j) ∈ D
      · exact mem_image.mpr ⟨_,mem _ c (by simp [spare]),rfl⟩
      by_cases t : some (side j true) ∈ D
      · exact mem_image.mpr ⟨_,mem _ t (by simp [spare]),rfl⟩
      have h := ((triples f g i hD j).resolve_left c).resolve_left t
      exact mem_image.mpr ⟨_,mem _ h (by simp [spare,c,t]),rfl⟩
    · by_cases hb : some (leafPair b true) ∈ D
      · exact mem_image.mpr ⟨_,mem _ hb (by simp [spare]),rfl⟩
      obtain ⟨h₁,h₂⟩ := pairs f g i hD b true hb
      exact mem_image.mpr ⟨_,mem _ h₂ (by simp [spare]),by simp [tag,h₁]⟩
  have h := (card_le_card all).trans card_image_le
  simp only [card_univ,Fintype.card_sum,Fintype.card_fin] at h
  have hsmall : R.card + (budget D).card = D.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hh := saved f g i hD hk
  change r+k+l+2 ≤ sInf costs
  omega

#print axioms saved
#print axioms lower
end Booster402
