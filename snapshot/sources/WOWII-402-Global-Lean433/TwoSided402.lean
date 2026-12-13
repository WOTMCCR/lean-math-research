import SquareExact402

/-!
Odd r makes r+2k−5 even. Distributing the cores in consecutive pairs and
the triangles in reverse round-robin order avoids a linear loss due to
integer capacities at the r low hubs.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2500000
namespace Square402
open Finset SimpleGraph Upper402 V
variable {r k l m a : ℕ}

def twice (k : ℕ) (hr : 0 < r) (i : Fin k) : Fin r :=
  ⟨i.val / 2 % r,Nat.mod_lt _ hr⟩

def backward (l : ℕ) (hr : 0 < r) (j : Fin l) : Fin r :=
  (cycle l hr j).rev

theorem backward_onto (hr : 0 < r) (hl : r ≤ l) :
    Function.Surjective (backward l hr) := by
  intro u
  obtain ⟨j,hj⟩ := cycle_onto hr hl u.rev
  exact ⟨j,by simp [backward,hj]⟩

theorem twice_bound (hr : 0 < r) (u : Fin r) (hk : k ≤ 2*(r*m+u.val)) :
    (fibre (twice k hr) u).card ≤ 2*m := by
  let q : Fin k → ℕ := fun i => 2*(i.val/2/r) + i.val%2
  have inj : Set.InjOn q (fibre (twice k hr) u) := by
    intro i hi j hj e
    have h₁ := congrArg Fin.val (mem_filter.mp hi).2
    have h₂ := congrArg Fin.val (mem_filter.mp hj).2
    change i.val / 2 % r = u.val at h₁
    change j.val / 2 % r = u.val at h₂
    change 2*(i.val/2/r)+i.val%2 = 2*(j.val/2/r)+j.val%2 at e
    have hq : i.val/2/r = j.val/2/r := by omega
    have hh : i.val/2 = j.val/2 := by
      rw [← Nat.mod_add_div (i.val/2) r,← Nat.mod_add_div (j.val/2) r,h₁,h₂,hq]
    exact Fin.ext (by omega)
  have sub : (fibre (twice k hr) u).image q ⊆ range (2*m) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have h₁ := congrArg Fin.val (mem_filter.mp hi).2
    change i.val / 2 % r = u.val at h₁
    have d := Nat.mod_add_div (i.val/2) r
    rw [h₁] at d
    have lt : i.val/2/r < m := by
      by_contra! e
      have := Nat.mul_le_mul_left r e
      omega
    apply mem_range.mpr
    unfold q
    omega
  have h := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at h
  exact h

theorem backward_bound (hr : 0 < r) (u : Fin r) (hl : l ≤ r*m + u.rev.val) :
    (fibre (backward l hr) u).card ≤ m := by
  let q : Fin l → ℕ := fun j => j.val / r
  have residue (j : Fin l) (hj : j ∈ fibre (backward l hr) u) : j.val % r = u.rev.val := by
    have he : (cycle l hr j).rev = u := (mem_filter.mp hj).2
    have hh := congrArg Fin.rev he
    rw [Fin.rev_rev] at hh
    exact congrArg Fin.val hh
  have inj : Set.InjOn q (fibre (backward l hr) u) := by
    intro i hi j hj e
    change i.val / r = j.val / r at e
    apply Fin.ext
    rw [← Nat.mod_add_div i.val r,← Nat.mod_add_div j.val r,residue i hi,residue j hj,e]
  have sub : (fibre (backward l hr) u).image q ⊆ range m := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    apply mem_range.mpr
    unfold q
    by_contra! e
    have d := Nat.mod_add_div j.val r
    rw [residue j hj] at d
    have := Nat.mul_le_mul_left r e
    omega
  have h := card_le_card sub
  rw [card_image_of_injOn inj,card_range] at h
  exact h

theorem packed (hr : 0 < r) (ha : a ≤ 2*r) (hk : k = 2*r+a)
    (hm : 2*m+5 = r+2*k) (hl : l + (a+1)/2 ≤ r*m) :
    Capacity (twice k hr) (backward l hr) := by
  intro u
  by_cases e : a ≤ 2*u.val
  · have h₁ := twice_bound (k:=k) (m:=1) hr u (by omega)
    have h₂ := backward_bound (l:=l) (m:=m) hr u (by omega)
    omega
  · have h₁ := twice_bound (k:=k) (m:=2) hr u (by omega)
    have hb : l ≤ r*(m-1)+u.rev.val := by
      have hh : 1 ≤ m := by omega
      rw [Nat.mul_sub, Nat.mul_one]
      have he : u.rev.val = r - (u.val+1) := rfl
      omega
    have h₂ := backward_bound hr u hb
    omega

theorem tune {n : ℕ} (hn : 500 ≤ n) :
    ∃ r k l m a : ℕ, 4 ≤ r ∧ 1 ≤ k ∧ a ≤ 2*r ∧ k = 2*r+a ∧
      r ≤ l ∧ l + (a+1)/2 ≤ r*m ∧ 2*m+5 = r+2*k ∧
      r+3*k+2*l+2 = n ∧ 6*r+2*k+8 ≤ Nat.sqrt (20*n)+10 := by
  let s := Nat.sqrt (n/5)
  let r := 2*((s-1)/2)+1
  have hs : 10 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hr : 9 ≤ r := by unfold r;omega
  have hr' : r ≤ s ∧ s+1 ≤ r+2 ∧ r%2 = 1 := by unfold r;omega
  have lo : 5*r^2 ≤ n := by
    have h : s^2 ≤ n/5 := Nat.sqrt_le' _
    have hl : 5*s^2 ≤ n := by omega
    nlinarith [hr'.1]
  have hi : n < 5*(r+2)^2 := by
    have h : n/5 < (s+1)^2 := Nat.lt_succ_sqrt' _
    have hu : n < 5*(s+1)^2 := by omega
    nlinarith [hr'.2.1]
  let P := fun a : ℕ => a ≤ 11 ∧ (r+a)%2 = n%2 ∧
    n ≤ 5*r^2+2*r+(2*r+2)*a+1
  have ex : ∃ a, P a := by
    by_cases e : (r+10)%2=n%2
    · exact ⟨10,by decide,e,by nlinarith⟩
    · exact ⟨11,by decide,by omega,by nlinarith⟩
  let a := Nat.find ex
  obtain ⟨ha,hpar,hcap⟩ : P a := Nat.find_spec ex
  let k := 2*r+a
  let m := (r+2*k-5)/2
  let l := (n-(r+3*k+2))/2
  have hm : 2*m+5 = r+2*k := by unfold m k;omega
  have bound : 3*r+3*k+2 ≤ n := by unfold k;nlinarith [Nat.mul_le_mul_left r hr]
  have cnt : r+3*k+2*l+2 = n := by unfold l k;omega
  have fits : l+(a+1)/2 ≤ r*m := by
    have p : 2*((a+1)/2) ≤ a+1 := by omega
    unfold k at hm cnt
    nlinarith [congrArg (fun x => r*x) hm]
  have cost : 6*r+2*k+8 ≤ Nat.sqrt (20*n)+10 := by
    by_cases h : a ≤ 1
    · have q : 10*r ≤ Nat.sqrt (20*n) := Nat.le_sqrt'.mpr (by nlinarith)
      unfold k
      omega
    have min : ¬ P (a-2) := Nat.find_min ex (show a-2 < a by omega)
    have prev : 5*r^2+2*r+(2*r+2)*(a-2)+1 < n := by
      by_contra! e
      exact min ⟨by omega,by omega,e⟩
    have ha' : 2 ≤ a := by omega
    have bb : 5*r^2+2*r*a+2*a ≤ n+2*r+2 := by
      have e : (2*r+2)*(a-2)+(2*r+2)*2 = (2*r+2)*a := by
        rw [← Nat.mul_add,Nat.sub_add_cancel ha']
      nlinarith
    have aa : (a-1)^2 ≤ 10*(a-1) := by
      have hh : a-1 ≤ 10 := by omega
      nlinarith [Nat.mul_le_mul_right (a-1) hh]
    have q : 10*r+2*(a-1) ≤ Nat.sqrt (20*n) := by
      apply Nat.le_sqrt'.mpr
      have e : r*(a-1)+r=r*a := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
      have e' : a-1+1=a := by omega
      nlinarith
    unfold k
    omega
  exact ⟨r,k,l,m,a,by omega,by unfold k;omega,by omega,rfl,by unfold l;omega,fits,hm,cnt,cost⟩

theorem sharp_examples {n : ℕ} (hn : 500 ≤ n) :
    ∃ (r k l : ℕ) (f : Fin k → Fin r) (g : Fin l → Fin r),
      Fintype.card (V r k l) = n ∧ (G f g).Connected ∧ (G f g).minDegree = 2 ∧
      (I (G f g)).card = 0 ∧ (X (G f g)).card = 0 ∧
      (G f g).totalDominationNumber = r+1 ∧ (G f g).kDominationNumber 2 = r+k+l+1 ∧
      2*n + 4*rhs (G f g) ≤ 4*(G f g).kDominationNumber 2 + Nat.sqrt (20*n) + 10 := by
  obtain ⟨r,k,l,m,a,hr,hk,ha,hk',hl,hfit,hm,he,cost⟩ := tune hn
  have hp : 0 < r := by omega
  let f := twice k hp
  let g := backward l hp
  have cap : Capacity f g := packed hp ha hk' hm hfit
  obtain ⟨hc,δ,hi,hx,ht,hγ,e⟩ := params f g hr hk (backward_onto hp hl) cap
  refine ⟨r,k,l,f,g,(order r k l).trans he,hc,δ,hi,hx,ht,hγ,?_⟩
  rw [order,he] at e
  omega

#print axioms packed
#print axioms tune
#print axioms sharp_examples
end Square402



set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
namespace Cheap402
open SimpleGraph Finset Upper402
variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

theorem strict_budget (T : Finset α) (ht : G.IsTotalDominating T)
    (ht2 : 2 ≤ T.card) (z : α) (hz : ∀ u ∈ T, G.Adj z u) (hd : 3 ≤ G.maxDegree) :
    Fintype.card α < (T.card - (small G T).card) * G.maxDegree + 2 * (small G T).card := by
  let L := small G T
  let H := T \ L
  let N := fun x => (G.neighborFinset x).erase z
  have sub : univ.erase z ⊆ H.biUnion N ∪ L.biUnion N := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := ht x
    have h : x ∈ N y := mem_erase.mpr ⟨(mem_erase.mp hx).1,(G.mem_neighborFinset _ _).mpr hxy.symm⟩
    by_cases e : y ∈ L
    · exact mem_union_right _ (mem_biUnion.mpr ⟨y,e,h⟩)
    · exact mem_union_left _ (mem_biUnion.mpr ⟨y,mem_sdiff.mpr ⟨hy,e⟩,h⟩)
  have size (x : α) (hx : x ∈ T) : (N x).card + 1 = G.degree x := by
    unfold N
    rw [card_erase_add_one ((G.mem_neighborFinset _ _).mpr (hz x hx).symm),
      card_neighborFinset_eq_degree]
  have a : (H.biUnion N).card ≤ H.card * (G.maxDegree-1) :=
    card_biUnion_le_card_mul H N _ (fun x hx => by
      have := size x (mem_sdiff.mp hx).1
      have := G.degree_le_maxDegree x
      omega)
  have b : (L.biUnion N).card ≤ L.card * 1 :=
    card_biUnion_le_card_mul L N _ (fun x hx => by
      have := size x (mem_filter.mp hx).1
      have := (mem_filter.mp hx).2
      omega)
  have h := ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add a b)
  have c : H.card = T.card - L.card := card_sdiff_of_subset (filter_subset _ _)
  have t : H.card + L.card = T.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have un := card_erase_add_one (mem_univ z)
  rw [card_univ] at un
  have e : H.card * (G.maxDegree-1)+H.card=H.card*G.maxDegree := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  change Fintype.card α < (T.card-L.card)*G.maxDegree + 2*L.card
  rw [← c]
  omega

theorem quadratic_strict {n r l d : ℕ} (hn : 13 ≤ n) (hd : 3 ≤ d) (h : n < r*d+2*l) :
    Nat.sqrt (20*n) < d+5*r+3*l := by
  have cross : 40*l ≤ 6*(d+5*r)*l+9*l^2 := by
    by_cases e : r = 0
    · subst r
      simp only [zero_mul] at h
      have hl : 5 ≤ l := by omega
      nlinarith [Nat.mul_le_mul_right l hl]
    · have hh : 7 ≤ d+5*r := by omega
      nlinarith [Nat.mul_le_mul_right l hh]
  have basic : 20*(r*d) ≤ (d+5*r)^2 := by
    have e : 20*((r:ℤ)*d) ≤ ((d:ℤ)+5*r)^2 := by nlinarith [sq_nonneg ((d:ℤ)-5*r)]
    exact_mod_cast e
  have sq : 20*n < (d+5*r+3*l)^2 := by
    nlinarith
  exact Nat.sqrt_lt'.mpr sq

theorem sharp_no_leaves (hc : G.Connected) (hn : 13 ≤ Fintype.card α) (δ : 2 ≤ G.minDegree) :
    4 * G.kDominationNumber 2 + Nat.sqrt (20*Fintype.card α) ≤
      2*Fintype.card α + 4*rhs G + 1 := by
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  by_cases hΔ : 3 ≤ G.maxDegree
  swap
  · obtain ⟨T,ht,htc,_⟩ := total_min G hc
    have h := degree_budget G T ht
    have low := Nat.mul_le_mul_left (T.card - (small G T).card) (show G.maxDegree ≤ 2 by omega)
    have cnt : (small G T).card ≤ T.card := card_filter_le _ _
    have b := total_bound G hc
    have weak : Nat.sqrt (20*Fintype.card α) ≤ 2 * Fintype.card α := by
      have sq : 20*Fintype.card α ≤ (2*Fintype.card α)^2 := by nlinarith
      simpa only [Nat.sqrt_eq'] using Nat.sqrt_le_sqrt sq
    unfold rhs
    omega
  obtain ⟨T,ht,htc,ht2⟩ := total_min G hc
  have q := quadratic hn hΔ (degree_budget G T ht)
  have cnt : (small G T).card ≤ T.card := card_filter_le _ _
  have use (z : α) (hz : z ∈ maxLayer G) (S : Finset α)
      (outside : ∀ y ∉ S, G.Adj z y → y ∉ X G → y ∈ free G S) :
      G.maxDegree ≤ S.card + (X G).card + (free G S).card := by
    have sub : G.neighborFinset z ⊆ (S ∪ X G) ∪ free G S := by
      intro y hy
      by_cases e : y ∈ S
      · exact mem_union_left _ (mem_union_left _ e)
      by_cases e' : y ∈ X G
      · exact mem_union_left _ (mem_union_right _ e')
      exact mem_union_right _ (outside y e ((G.mem_neighborFinset _ _).mp hy) e')
    have bound := (card_le_card sub).trans (card_union_le _ _)
    rw [card_neighborFinset_eq_degree,(mem_filter.mp hz).2] at bound
    exact bound.trans (Nat.add_le_add_right (card_union_le _ _) _)
  by_cases inc : maxLayer G ⊆ T
  · obtain ⟨z,hz⟩ := G.exists_maximal_degree_vertex
    have hm : z ∈ maxLayer G := mem_filter.mpr ⟨mem_univ _,hz.symm⟩
    have h : G.maxDegree ≤ T.card + (X G).card + (free G T).card := use z hm T (by
      intro y hy hzy he
      have pos : 0 < ((maxLayer G).filter (G.Adj y)).card :=
        card_pos.mpr ⟨z,mem_filter.mpr ⟨hm,hzy.symm⟩⟩
      have ne : ((maxLayer G).filter (G.Adj y)).card ≠ 1 :=
        fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩)
      have two : 2 ≤ ((maxLayer G).filter (G.Adj y)).card := by omega
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hy⟩,
        two.trans (card_le_card (filter_subset_filter _ inc))⟩)
    have e := residual G δ T ht
    unfold rhs
    omega
  obtain ⟨z,hz,hzt⟩ := not_subset.mp inc
  have sub : small G (insert z T) ⊆ small G T := by
    intro x hx
    obtain ⟨hxs,h2⟩ := mem_filter.mp hx
    rcases mem_insert.mp hxs with e|e
    · subst x
      have := (mem_filter.mp hz).2
      omega
    · exact mem_filter.mpr ⟨e,h2⟩
  have total : G.IsTotalDominating ((insert z T : Finset α) : Set α) := by
    intro x
    obtain ⟨y,hy,hxy⟩ := ht x
    exact ⟨_,mem_insert_of_mem hy,hxy⟩
  let S := insert z T
  have hsub : G.neighborFinset z ⊆ T ∪ free G S := by
    intro y hy
    have hzy := (G.mem_neighborFinset _ _).mp hy
    by_cases e : y ∈ T
    · exact mem_union_left _ e
    have ny : y ∉ S := fun h => (mem_insert.mp h).elim (fun he => hzy.ne he.symm) e
    obtain ⟨u,hu,hyu⟩ := ht y
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,ny⟩,
      one_lt_card_iff.mpr ⟨z,u,mem_filter.mpr ⟨mem_insert_self _ _,hzy.symm⟩,
        mem_filter.mpr ⟨mem_insert_of_mem hu,hyu⟩,fun h => hzt (h.symm ▸ hu)⟩⟩)
  have cardS : S.card = T.card+1 := card_insert_of_notMem hzt
  have b := card_le_card sub
  change (small G S).card ≤ (small G T).card at b
  have e := residual G δ S total
  have cardZ : (G.neighborFinset z).card = G.maxDegree :=
    (G.card_neighborFinset_eq_degree z).trans (mem_filter.mp hz).2
  have hu := card_union_le T (free G S)
  unfold rhs
  by_cases full : ∀ u ∈ T, G.Adj z u
  · have h := card_le_card hsub
    have qq := quadratic_strict hn hΔ (strict_budget G T ht ht2 z full hΔ)
    omega
  push Not at full
  obtain ⟨u,hu',hzu⟩ := full
  have proper : G.neighborFinset z ⊂ T ∪ free G S := by
    refine ⟨hsub,fun h => hzu ?_⟩
    exact (G.mem_neighborFinset _ _).mp (h (mem_union_left _ hu'))
  have := card_lt_card proper
  omega

#print axioms strict_budget
#print axioms quadratic_strict
#print axioms sharp_no_leaves
end Cheap402
