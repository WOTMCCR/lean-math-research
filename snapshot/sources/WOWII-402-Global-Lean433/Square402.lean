import Cheap402

/-!
Asymptotically second-order optimal no-leaf examples, with explicit constants.
Each low hub carries several triangle pairs. Each three-vertex block consists
of a core adjacent to one low hub and to both of its own side vertices.
Two nonadjacent peaks see every low hub and every side vertex.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000
namespace Square402
open Finset SimpleGraph Upper402

inductive V (r k l : ℕ)
  | peak : Bool → V r k l
  | hub : Fin r → V r k l
  | core : Fin k → V r k l
  | side : Fin k → Bool → V r k l
  | leafPair : Fin l → Bool → V r k l
deriving DecidableEq

open V
variable {r k l : ℕ}

def code : V r k l ≃ Bool ⊕ Fin r ⊕ Fin k ⊕ (Fin k × Bool) ⊕ (Fin l × Bool) where
  toFun
    | peak t => .inl t
    | hub u => .inr (.inl u)
    | core i => .inr (.inr (.inl i))
    | side i t => .inr (.inr (.inr (.inl (i,t))))
    | leafPair j t => .inr (.inr (.inr (.inr (j,t))))
  invFun
    | .inl t => peak t
    | .inr (.inl u) => hub u
    | .inr (.inr (.inl i)) => core i
    | .inr (.inr (.inr (.inl (i,t)))) => side i t
    | .inr (.inr (.inr (.inr (j,t)))) => leafPair j t
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (x|x|x|⟨i,t⟩|⟨i,t⟩) <;> rfl

instance : Fintype (V r k l) := Fintype.ofEquiv _ code.symm
instance : Nonempty (V r k l) := ⟨peak false⟩

theorem order (r k l : ℕ) : Fintype.card (V r k l) = r + 3*k + 2*l + 2 := by
  rw [Fintype.card_congr code]
  simp
  omega

variable (f : Fin k → Fin r) (g : Fin l → Fin r)

def rel : V r k l → V r k l → Prop
  | peak _,hub _ | hub _,peak _ => True
  | peak _,side _ _ | side _ _,peak _ => True
  | hub u,core i | core i,hub u => u = f i
  | hub u,leafPair j _ | leafPair j _,hub u => u = g j
  | core i,side j _ | side j _,core i => i = j
  | leafPair i t,leafPair j b => i = j ∧ t ≠ b
  | _,_ => False

instance : DecidableRel (rel f g) := by
  intro x y
  cases x <;> cases y <;> unfold rel <;> infer_instance

def G : SimpleGraph (V r k l) where
  Adj := rel f g
  symm := by
    constructor
    intro x y
    cases x <;> cases y <;> simp [rel,eq_comm]
  loopless := by
    constructor
    intro x
    cases x <;> simp [rel]

instance : DecidableRel (G f g).Adj := inferInstanceAs (DecidableRel (rel f g))

def H (r k l : ℕ) : Finset (V r k l) := {peak true,peak false}
def U (r k l : ℕ) : Finset (V r k l) := univ.image hub
def W (r k l : ℕ) : Finset (V r k l) :=
  univ.image fun p : Fin k × Bool => side p.1 p.2

def fibre {a b : ℕ} (e : Fin a → Fin b) (u : Fin b) :=
  univ.filter fun i => e i = u

theorem np (t : Bool) : (G f g).neighborFinset (peak t) = U r k l ∪ W r k l := by
  ext x
  rw [mem_neighborFinset]
  cases x <;> simp [G,rel,U,W]

theorem nu (u : Fin r) : (G f g).neighborFinset (hub u) =
    H r k l ∪ ((fibre f u).image core ∪
      ((fibre g u) ×ˢ (univ : Finset Bool)).image (fun p => leafPair p.1 p.2)) := by
  ext x
  rw [mem_neighborFinset]
  cases x with
  | peak t => cases t <;> simp [G,rel,H]
  | _ => simp [G,rel,H,fibre] <;> exact eq_comm

theorem nc (i : Fin k) : (G f g).neighborFinset (core i) =
    {hub (f i),side i false,side i true} := by
  ext x
  rw [mem_neighborFinset]
  cases x with
  | side j t => cases t <;> simp [G,rel,eq_comm]
  | _ => simp [G,rel]

theorem ns (i : Fin k) (t : Bool) : (G f g).neighborFinset (side i t) =
    insert (core i) (H r k l) := by
  ext x
  rw [mem_neighborFinset]
  cases x with
  | peak b => cases b <;> simp [G,rel,H]
  | _ => simp [G,rel,H]

theorem nl (j : Fin l) (t : Bool) : (G f g).neighborFinset (leafPair j t) =
    {hub (g j),leafPair j (!t)} := by
  ext x
  rw [mem_neighborFinset]
  cases x with
  | leafPair i b => cases t <;> cases b <;> simp [G,rel,eq_comm]
  | _ => simp [G,rel]

theorem hcard (r k l : ℕ) : (H r k l).card = 2 := by simp [H]

theorem ucard (r k l : ℕ) : (U r k l).card = r := by
  unfold U
  rw [card_image_of_injective _ (fun _ _ e => V.hub.inj e),card_univ,Fintype.card_fin]

theorem wcard (r k l : ℕ) : (W r k l).card = k*2 := by
  unfold W
  rw [card_image_of_injective]
  · simp
  · rintro ⟨i,t⟩ ⟨j,b⟩ h
    exact Prod.ext (V.side.inj h).1 (V.side.inj h).2

theorem dp (t : Bool) : (G f g).degree (peak t) = r+2*k := by
  have d : Disjoint (U r k l) (W r k l) := by
    simp [Finset.disjoint_left,U,W]
  rw [← card_neighborFinset_eq_degree,np,card_union_of_disjoint d,ucard,wcard]
  omega

theorem du_le (u : Fin r) : (G f g).degree (hub u) ≤
    2 + ((fibre f u).card + 2*(fibre g u).card) := by
  rw [← card_neighborFinset_eq_degree,nu]
  refine (card_union_le _ _).trans (Nat.add_le_add (hcard _ _ _).le
    ((card_union_le _ _).trans (Nat.add_le_add card_image_le (card_image_le.trans ?_))))
  rw [card_product,card_univ,Fintype.card_bool,Nat.mul_comm]

theorem du_gt (u : Fin r) (hg : Function.Surjective g) : 2 < (G f g).degree (hub u) := by
  obtain ⟨j,rfl⟩ := hg u
  have sub : insert (leafPair j false) (H r k l) ⊆ (G f g).neighborFinset (hub (g j)) := by
    rw [nu]
    exact insert_subset (mem_union_right _ (mem_union_right _ (mem_image.mpr
      ⟨(j,false),by simp [fibre],rfl⟩))) subset_union_left
  have h := card_le_card sub
  rw [card_insert_of_notMem (by simp [H]),hcard,card_neighborFinset_eq_degree] at h
  exact h

theorem dc (i : Fin k) : (G f g).degree (core i) = 3 := by
  rw [← card_neighborFinset_eq_degree,nc]
  simp

theorem ds (i : Fin k) (t : Bool) : (G f g).degree (side i t) = 3 := by
  rw [← card_neighborFinset_eq_degree,ns]
  simp [H]

theorem dl (j : Fin l) (t : Bool) : (G f g).degree (leafPair j t) = 2 := by
  rw [← card_neighborFinset_eq_degree,nl]
  simp

def Capacity : Prop :=
  ∀ u : Fin r, 2 + ((fibre f u).card + 2 * (fibre g u).card) < r + 2*k

theorem minimum (hr : 4 ≤ r) (hg : Function.Surjective g) : (G f g).minDegree = 2 := by
  obtain ⟨j,_⟩ := hg ⟨0,by omega⟩
  apply le_antisymm (((G f g).minDegree_le_degree (leafPair j true)).trans (dl _ _ _ _).le)
  apply (G f g).le_minDegree_of_forall_le_degree
  intro x
  cases x with
  | hub u => exact (du_gt f g u hg).le
  | _ => simp only [dp,dc,ds,dl]; omega

theorem low (hr : 4 ≤ r) (hg : Function.Surjective g) :
    (I (G f g)).card = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hx,hout⟩ := mem_filter.mp hx
  have d := (mem_filter.mp hx).2
  rw [minimum f g hr hg] at d
  cases x with
  | hub u => exact (du_gt f g u hg).ne d.symm
  | leafPair j t =>
    apply hout (leafPair j (!t))
    · exact mem_filter.mpr ⟨mem_univ _,(dl _ _ _ _).trans (minimum f g hr hg).symm⟩
    · cases t <;> simp [G,rel]
  | _ => simp only [dp,dc,ds] at d; omega

theorem high (hr : 4 ≤ r) (hc : Capacity f g) : maxLayer (G f g) = H r k l := by
  have du (u : Fin r) := lt_of_le_of_lt (du_le f g u) (hc u)
  have hm : (G f g).maxDegree = r + 2*k := by
    apply le_antisymm _ ((dp f g true).ge.trans ((G f g).degree_le_maxDegree _))
    apply (G f g).maxDegree_le_of_forall_degree_le
    intro x
    cases x with
    | hub u => exact (du u).le
    | _ => simp only [dp,dc,ds,dl]; omega
  ext x
  simp only [maxLayer,mem_filter,mem_univ,true_and,hm]
  cases x with
  | peak t => cases t <;> simp [dp,H]
  | hub u => simp [H,(du u).ne]
  | _ => simp [H,dc,ds,dl]; omega

theorem exceptional (hr : 4 ≤ r) (hc : Capacity f g) :
    (X (G f g)).card = 0 := by
  rw [X,high f g hr hc]
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro x hx
  have e := (mem_filter.mp hx).2
  rw [H,filter_insert,filter_singleton] at e
  cases x <;> simp [G,rel] at e

theorem total_set (hr : 4 ≤ r) : (G f g).IsTotalNDominatingSet (r+1)
    (insert (peak false) (U r k l)) := by
  constructor
  · have hp : peak false ∈ insert (peak false) (U r k l) := mem_insert_self _ _
    have hu (u : Fin r) : hub u ∈ insert (peak false) (U r k l) :=
      mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
    intro x
    cases x with
    | peak t => exact ⟨_,hu ⟨0,by omega⟩,True.intro⟩
    | hub u => exact ⟨_,hp,True.intro⟩
    | core i => exact ⟨_,hu (f i),rfl⟩
    | side i t => exact ⟨_,hp,True.intro⟩
    | leafPair j t => exact ⟨_,hu (g j),rfl⟩
  · rw [card_insert_of_notMem (by simp [U]),ucard]

theorem connected (hr : 4 ≤ r) : (G f g).Connected := by
  have reach : ∀ x, (G f g).Reachable (peak false) x := by
    intro x
    obtain ⟨y,hy,hxy⟩ := (total_set f g hr).isTotalDominating x
    change y ∈ insert (peak false) (U r k l) at hy
    rcases mem_insert.mp hy with rfl|hu
    · exact hxy.symm.reachable
    · obtain ⟨u,_,rfl⟩ := mem_image.mp hu
      exact (show (G f g).Adj (peak false) (hub u) from True.intro).reachable.trans hxy.symm.reachable
  exact (connected_iff (G f g)).mpr ⟨fun x y => (reach x).symm.trans (reach y),inferInstance⟩

theorem rhs_le (hr : 4 ≤ r) (hg : Function.Surjective g) (hc : Capacity f g) :
    rhs (G f g) ≤ 2*(r+1) := by
  have ht : (G f g).totalDominationNumber ≤ r+1 := Nat.sInf_le ⟨_,total_set f g hr⟩
  rw [rhs,low f g hr hg,exceptional f g hr hc]
  omega

#print axioms minimum
#print axioms low
#print axioms exceptional
#print axioms connected
#print axioms rhs_le

theorem missing {D : Finset (V r k l)} (hd : (G f g).IsKDominating 2 D)
    (j : Fin l) (t : Bool) (hn : leafPair j t ∉ D) :
    hub (g j) ∈ D ∧ leafPair j (!t) ∈ D := by
  have sub : D.filter ((G f g).Adj (leafPair j t)) ⊆ (G f g).neighborFinset (leafPair j t) :=
    fun _ h => (mem_neighborFinset _ _ _).mpr (mem_filter.mp h).2
  have eq := eq_of_subset_of_card_le sub
    (by rw [card_neighborFinset_eq_degree,dl];exact hd _ hn)
  rw [nl] at eq
  have hs := filter_subset ((G f g).Adj (leafPair j t)) D
  rw [eq] at hs
  exact ⟨hs (mem_insert_self _ _),hs (mem_insert_of_mem (mem_singleton_self _))⟩

theorem triples {D : Finset (V r k l)} (hd : (G f g).IsKDominating 2 D)
    (i : Fin k) : core i ∈ D ∨ ∃ t, side i t ∈ D := by
  by_contra! h
  have sub : D.filter ((G f g).Adj (core i)) ⊆ {hub (f i)} := by
    intro x hx
    obtain ⟨hx,hxy⟩ := mem_filter.mp hx
    rw [← mem_neighborFinset,nc] at hxy
    rcases mem_insert.mp hxy with e|e
    · exact mem_singleton.mpr e
    rcases mem_insert.mp e with e|e
    · exact False.elim (h.2 false (e ▸ hx))
    · exact False.elim (h.2 true ((mem_singleton.mp e) ▸ hx))
  have e := (hd _ h.1).trans (card_le_card sub)
  rw [card_singleton] at e
  omega

def tag (u : Fin r) (D : Finset (V r k l)) : V r k l → Fin r ⊕ Fin k ⊕ Fin l
  | peak _ => .inl u
  | hub v => .inl v
  | core i | side i _ => .inr (.inl i)
  | leafPair j false => if hub (g j) ∈ D then .inr (.inr j) else .inl (g j)
  | leafPair j true => .inr (.inr j)

theorem lower (hr : 4 ≤ r) (hg : Function.Surjective g) :
    r + k + l ≤ (G f g).kDominationNumber 2 := by
  let costs : Set ℕ := {n | ∃ D : Finset (V r k l), (G f g).IsKDominating 2 D ∧ D.card = n}
  have hex : costs.Nonempty := ⟨_,univ,by simp [IsKDominating],rfl⟩
  obtain ⟨D,hd,he⟩ := Nat.sInf_mem hex
  let u : Fin r := ⟨0,by omega⟩
  have all : univ ⊆ D.image (tag g u D) := by
    rintro (v|i|j) _
    · by_cases hv : hub v ∈ D
      · exact mem_image.mpr ⟨_,hv,rfl⟩
      obtain ⟨j,rfl⟩ := hg v
      have hj : leafPair j false ∈ D := by
        by_contra hn
        exact hv (missing f g hd j false hn).1
      exact mem_image.mpr ⟨_,hj,by simp [tag,hv]⟩
    · rcases triples f g hd i with hi|⟨t,ht⟩
      · exact mem_image.mpr ⟨_,hi,rfl⟩
      · exact mem_image.mpr ⟨_,ht,rfl⟩
    · by_cases hj : leafPair j true ∈ D
      · exact mem_image.mpr ⟨_,hj,rfl⟩
      obtain ⟨h₁,h₂⟩ := missing f g hd j true hj
      exact mem_image.mpr ⟨_,h₂,by simp [tag,h₁]⟩
  have h := (card_le_card all).trans card_image_le
  simp only [card_univ,Fintype.card_sum,Fintype.card_fin] at h
  change r + k + l ≤ sInf costs
  omega

#print axioms lower
end Square402


/-!
Choose the number of low hubs to be floor(sqrt(n/5))+2. There are 2r or
2r+1 three-vertex blocks, to absorb parity. Allocate blocks and pairs in
round-robin order so that the two peaks remain the only maximum-degree
vertices, including at the ends of the intervals between consecutive squares.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000
namespace Square402
open Finset SimpleGraph Upper402

variable {r k l m : ℕ}

def cycle (k : ℕ) (hr : 0 < r) (x : Fin k) : Fin r :=
  ⟨x.val % r,Nat.mod_lt _ hr⟩

theorem cycle_onto (hr : 0 < r) (hk : r ≤ k) : Function.Surjective (cycle k hr) := by
  intro u
  refine ⟨⟨u.val,u.isLt.trans_le hk⟩,Fin.ext ?_⟩
  exact Nat.mod_eq_of_lt u.isLt

theorem fibre_cycle (hr : 0 < r) (hk : k ≤ r*m) (u : Fin r) :
    (fibre (cycle k hr) u).card ≤ m := by
  let q : Fin k → ℕ := fun i => i.val / r
  have inj : Set.InjOn q (fibre (cycle k hr) u) := by
    intro i hi j hj e
    have h₁ := congrArg Fin.val (mem_filter.mp hi).2
    have h₂ := congrArg Fin.val (mem_filter.mp hj).2
    change i.val % r = u.val at h₁
    change j.val % r = u.val at h₂
    change i.val / r = j.val / r at e
    apply Fin.ext
    rw [← Nat.mod_add_div i.val r,← Nat.mod_add_div j.val r,h₁,h₂,e]
  have sub : (fibre (cycle k hr) u).image q ⊆ range m := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hr).mpr
    rw [Nat.mul_comm]
    exact i.isLt.trans_le hk
  have h := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at h
  exact h

theorem sizes {n : ℕ} (hn : 500 ≤ n) :
    ∃ r k l m : ℕ, 4 ≤ r ∧ 2*r ≤ k ∧ k ≤ 2*r+1 ∧ r ≤ l ∧ l ≤ r*m ∧
      5+2*m < r+2*k ∧ r+3*k+2*l+2 = n ∧ 6*r+2*k+12 ≤ Nat.sqrt (20*n)+34 := by
  let s := Nat.sqrt (n/5)
  have hs : 10 ≤ s := Nat.le_sqrt.mpr (by omega)
  have lo : 5*s^2 ≤ n := by
    have h : s^2 ≤ n/5 := Nat.sqrt_le' _
    omega
  have hi : n < 5*(s+1)^2 := by
    have h : n/5 < (s+1)^2 := Nat.lt_succ_sqrt' _
    omega
  let r := s+2
  have big : 10*r+5 ≤ n := by
    unfold r
    nlinarith [Nat.mul_le_mul_left s hs]
  let k := 2*r+(n-(7*r+2))%2
  let l := (n-(r+3*k+2))/2
  let m := (5*r-6)/2
  have hk : 2*r ≤ k ∧ k ≤ 2*r+1 := by unfold k;omega
  have he : r+3*k+2*l+2 = n := by unfold l k;omega
  have hm : 5*r ≤ 2*m+7 ∧ 2*m+6 ≤ 5*r := by unfold m r;omega
  have cap : l ≤ r*m := by
    have t : n+10*r ≤ 5*r^2+5 := by
      unfold r
      nlinarith
    nlinarith [Nat.mul_le_mul_left r hm.1,hk.1,show 1 ≤ r by unfold r;omega]
  have bound : 10*s ≤ Nat.sqrt (20*n) := by
    apply Nat.le_sqrt'.mpr
    nlinarith
  refine ⟨r,k,l,m,?_,hk.1,hk.2,?_,cap,?_,he,?_⟩ <;> unfold r at * <;> omega

theorem every_order {n : ℕ} (hn : 500 ≤ n) :
    ∃ (r k l : ℕ) (f : Fin k → Fin r) (g : Fin l → Fin r),
      Fintype.card (V r k l) = n ∧ (G f g).Connected ∧ (G f g).minDegree = 2 ∧
      (I (G f g)).card = 0 ∧ (X (G f g)).card = 0 ∧
      2*n + 4*rhs (G f g) ≤ 4*(G f g).kDominationNumber 2 + Nat.sqrt (20*n) + 34 := by
  obtain ⟨r,k,l,m,hr,hlk,huk,hl,hm,hcap,he,hs⟩ := sizes hn
  have hpos : 0 < r := by omega
  let f := cycle k hpos
  let g := cycle l hpos
  have surj : Function.Surjective g := cycle_onto hpos hl
  have cap : Capacity f g := by
    intro u
    have a : (fibre f u).card ≤ 3 := fibre_cycle hpos (by omega) u
    have b : (fibre g u).card ≤ m := fibre_cycle hpos hm u
    omega
  refine ⟨r,k,l,f,g,(order _ _ _).trans he,connected f g hr,minimum f g hr surj,
    low f g hr surj,exceptional f g hr cap,?_⟩
  have a := lower f g hr surj
  have b := rhs_le f g hr surj cap
  omega

#print axioms cycle_onto
#print axioms fibre_cycle
#print axioms sizes
#print axioms every_order
end Square402
