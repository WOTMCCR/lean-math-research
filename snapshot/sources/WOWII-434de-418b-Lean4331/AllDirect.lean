/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PathExcess
open SimpleGraph Finset

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}

theorem extend {B J : Finset α} (sub : J ⊆ B) (hi : G.IsIndepSet (↑J : Set α)) :
    ∃ D : Finset α, J ⊆ D ∧ D ⊆ B ∧ G.IsIndepSet D ∧
      ∀ v ∈ B, v ∈ D ∨ ∃ w ∈ D, G.Adj v w := by
  classical
  let choices := B.powerset.filter fun K => J ⊆ K ∧ G.IsIndepSet K
  have hJ : J ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr sub, Subset.rfl, hi⟩
  obtain ⟨D, hd, hm⟩ := exists_max_image choices card ⟨J, hJ⟩
  obtain ⟨hdB, hj, hiD⟩ := mem_filter.mp hd
  have db := mem_powerset.mp hdB
  refine ⟨D, hj, db, hiD, ?_⟩
  intro v hv
  by_cases h : v ∈ D
  · exact Or.inl h
  right
  by_contra hc
  have hind : G.IsIndepSet (↑(insert v D) : Set α) := by
    rw [isIndepSet_iff]
    intro a ha b hb ne e
    rcases mem_insert.mp ha with rfl | ha1
    · rcases mem_insert.mp hb with rfl | hb1
      · exact ne rfl
      · exact hc ⟨b, hb1, e⟩
    · rcases mem_insert.mp hb with rfl | hb1
      · exact hc ⟨a, ha1, e.symm⟩
      · exact (G.isIndepSet_iff.mp hiD) ha1 hb1 ne e
  have bigger : insert v D ∈ choices := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hv db), Subset.trans hj (subset_insert _ _), hind⟩
  have bad := hm _ bigger
  rw [card_insert_of_notMem h] at bad
  omega

theorem favor (G : SimpleGraph α) [Fintype α] (B : Finset α) :
    ∃ D : Finset α, G.IsIndepSet D ∧ G.IsDominating D ∧
    ∀ v ∈ B, v ∈ D ∨ ∃ w ∈ D, w ∈ B ∧ G.Adj v w := by
  have empty : G.IsIndepSet (↑(∅ : Finset α) : Set α) := by
    rw [isIndepSet_iff]
    intro a ha
    simp at ha
  obtain ⟨I, _, ib, hi, di⟩ := extend (empty_subset B) empty
  obtain ⟨D, id', _, hd, dd⟩ := extend (subset_univ I) hi
  refine ⟨D, hd, fun v => dd v (mem_univ v), ?_⟩
  intro v hv
  rcases di v hv with h | ⟨w, hw, e⟩
  · exact Or.inl (id' h)
  · exact Or.inr ⟨w, id' hw, ib hw, e⟩

variable [Fintype α]

theorem outside_indep {D A : Finset α} (hd : G.IsIndepSet D) :
    (D \ A).card ≤ (G.induce (↑Aᶜ : Set α)).indepNum := by
  let K := D.subtype (· ∈ (↑Aᶜ : Set α))
  have hi : (G.induce (↑Aᶜ : Set α)).IsIndepSet K := by
    rw [isIndepSet_iff]
    intro a ha b hb ne
    exact (G.isIndepSet_iff.mp hd) (mem_subtype.mp ha) (mem_subtype.mp hb)
      (fun e => ne (Subtype.ext e))
  have he : K.card = (D \ A).card := by
    unfold K
    rw [card_subtype]
    congr 1
    ext v
    simp
  exact he ▸ hi.card_le_indepNum

theorem charge [DecidableRel G.Adj] {U T : Finset α} (hu : U ⊆ T)
    (h : ∀ x ∈ U, ∃ y ∈ T, y ∉ U ∧ G.Adj x y) :
    U.card ≤ (internalEdges G T).card := by
  let f (x : α) := if hx : x ∈ U then Classical.choose (h x hx) else x
  have hf : ∀ x, x ∈ U → f x ∈ T ∧ f x ∉ U ∧ G.Adj x (f x) := by
    intro x hx
    dsimp only [f]
    rw [dif_pos hx]
    exact Classical.choose_spec (h x hx)
  apply card_le_card_of_injOn (fun x => s(x, f x))
  · intro x hx
    refine mem_filter.mpr ⟨mem_edgeFinset.mpr ((G.mem_edgeSet).mpr (hf x hx).2.2), ?_⟩
    rw [Sym2.toFinset_mk_eq]
    exact insert_subset (hu hx) (singleton_subset_iff.mpr (hf x hx).1)
  · intro x hx y hy he
    rcases Sym2.eq_iff.mp he with ⟨e, _⟩ | ⟨e, _⟩
    · exact e
    · exact False.elim ((hf y hy).2.1 (e ▸ (show x ∈ U from hx)))

end PathExcess

namespace PathExcess
open SimpleGraph Finset

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}

def count (T s : Finset α) : ℕ :=
  (s.filter (· ∈ T)).card

theorem count_insert (T : Finset α) {s : Finset α} {u : α} (hu : u ∉ s) :
    count T (insert u s) = count T s + if u ∈ T then 1 else 0 := by
  unfold count
  rw [filter_insert]
  split
  · exact card_insert_of_notMem (fun h => hu (mem_filter.mp h).1)
  · exact (Nat.add_zero _).symm

theorem score {W S : Finset α}
    (dis : ∀ x ∈ W, x ∉ S)
    (nbr : ∀ x ∈ W, ∀ y, G.Adj x y → y ∈ S)
    {u t : α} (p : G.Walk u t) (hp : p.IsPath) :
    count W p.support.toFinset ≤ count S p.support.toFinset + 1 ∧
    (u ∉ W → count W p.support.toFinset ≤ count S p.support.toFinset) ∧
    ((∃ z ∈ p.support.toFinset, z ∉ W ∧ z ∉ S) →
      count W p.support.toFinset ≤ count S p.support.toFinset ∧
      (u ∈ S → count W p.support.toFinset + 1 ≤ count S p.support.toFinset)) := by
  induction p with
  | @nil u =>
    by_cases hw : u ∈ W
    · simp [count, Finset.filter_singleton, hw, dis _ hw]
    · by_cases hs : u ∈ S <;> simp [count, Finset.filter_singleton, hw, hs]
  | @cons u v t h p ih =>
    obtain ⟨hp', hn⟩ := (Walk.cons_isPath_iff h p).mp hp
    obtain ⟨one, start, strict⟩ := ih hp'
    have fresh : u ∉ p.support.toFinset := by simpa using hn
    rw [Walk.support_cons, List.toFinset_cons, count_insert W fresh, count_insert S fresh]
    by_cases hw : u ∈ W
    · have hs := dis _ hw
      have vs := nbr u hw v h
      have vw : v ∉ W := fun hv => dis _ hv vs
      have st := start vw
      rw [if_pos hw, if_neg hs]
      refine ⟨by omega, fun n => False.elim (n hw), ?_⟩
      rintro ⟨z, hz, zw, zs⟩
      have tail := (mem_insert.mp hz).resolve_left (fun e => zw (e ▸ hw))
      have drop := (strict ⟨z, tail, zw, zs⟩).2 vs
      exact ⟨by omega, fun n => False.elim (hs n)⟩
    · by_cases hs : u ∈ S
      · rw [if_neg hw, if_pos hs]
        refine ⟨by omega, fun _ => by omega, ?_⟩
        rintro ⟨z, hz, zw, zs⟩
        have tail := (mem_insert.mp hz).resolve_left (fun e => zs (e ▸ hs))
        have drop := (strict ⟨z, tail, zw, zs⟩).1
        exact ⟨by omega, fun _ => by omega⟩
      · have vw : v ∉ W := fun hv => hs (nbr v hv u h.symm)
        have st := start vw
        rw [if_neg hw, if_neg hs]
        exact ⟨by omega, fun _ => by omega, fun _ => ⟨by omega, fun n => False.elim (hs n)⟩⟩

variable [Fintype α]

theorem count_cover {P : Finset (Finset α)} (hp : G.IsPathCover P) (T : Finset α) :
    ∑ s ∈ P, count T s = T.card := by
  have hu : P.biUnion id = (univ : Finset α) := Subset.antisymm (subset_univ _) hp.2.1
  have hd : (↑P : Set (Finset α)).PairwiseDisjoint (fun s => s.filter (· ∈ T)) := by
    intro s hs t ht ne
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (hp.1 s hs t ht ne)
  unfold count
  rw [← card_biUnion hd]
  change ((P.biUnion fun s => (id s).filter (· ∈ T)).card = T.card)
  rw [← filter_biUnion, hu]
  simp

theorem cover_strict {W S : Finset α}
    (dis : ∀ x ∈ W, x ∉ S) (nbr : ∀ x ∈ W, ∀ y, G.Adj x y → y ∈ S)
    {z : α} (zw : z ∉ W) (zs : z ∉ S)
    {P : Finset (Finset α)} (hp : G.IsPathCover P) : W.card < S.card + P.card := by
  have h : (∑ s ∈ P, count W s) < ∑ s ∈ P, (count S s + 1) := by
    apply sum_lt_sum
    · intro s hs
      obtain ⟨u, v, p, hp', rfl⟩ := hp.2.2 s hs
      exact (score dis nbr p hp').1
    · obtain ⟨s, hs, hz⟩ := mem_biUnion.mp (hp.2.1 (mem_univ z))
      obtain ⟨u, v, p, hp', rfl⟩ := hp.2.2 s hs
      exact ⟨_, hs, Nat.lt_succ_of_le ((score dis nbr p hp').2.2 ⟨z, hz, zw, zs⟩).1⟩
  rw [sum_add_distrib, count_cover hp W, count_cover hp S, sum_const, smul_eq_mul,
    Nat.mul_one] at h
  exact h

theorem minCover (G : SimpleGraph α) :
    ∃ P : Finset (Finset α), P.card = G.pathCoverNumber ∧ G.IsPathCover P := by
  let P : Finset (Finset α) := univ.image fun x => {x}
  have hp : G.IsPathCover P := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs t ht ne
      obtain ⟨x, _, rfl⟩ := mem_image.mp hs
      obtain ⟨y, _, rfl⟩ := mem_image.mp ht
      simpa using ne
    · intro x hx
      exact mem_biUnion.mpr ⟨{x}, mem_image.mpr ⟨x, hx, rfl⟩, mem_singleton_self _⟩
    · intro s hs
      obtain ⟨x, _, rfl⟩ := mem_image.mp hs
      exact ⟨x, x, .nil, by simp, by simp⟩
  exact Nat.sInf_mem (s := { k | ∃ Q : Finset (Finset α), Q.card = k ∧ G.IsPathCover Q })
    ⟨P.card, P, rfl, hp⟩

theorem minCover_pos (G : SimpleGraph α) [Nonempty α] : 0 < G.pathCoverNumber := by
  obtain ⟨P, he, hp⟩ := minCover G
  obtain ⟨x⟩ := ‹Nonempty α›
  obtain ⟨s, hs, _⟩ := mem_biUnion.mp (hp.2.1 (mem_univ x))
  exact he ▸ card_pos.mpr ⟨s, hs⟩

end PathExcess

namespace PathExcess
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

def neighborhood (G : SimpleGraph α) [DecidableRel G.Adj] (A : Finset α) : Finset α :=
  Finset.univ.filter fun v => ∃ u ∈ A, G.Adj u v

omit [DecidableEq α] in
theorem mem_neighborhood [DecidableRel G.Adj] {A : Finset α} {v : α} :
    v ∈ neighborhood G A ↔ ∃ u ∈ A, G.Adj u v :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩

omit [DecidableEq α] in
theorem neighborhood_mono [DecidableRel G.Adj] {A B : Finset α} (h : A ⊆ B) :
    neighborhood G A ⊆ neighborhood G B := by
  intro x hx
  obtain ⟨v, hv, e⟩ := mem_neighborhood.mp hx
  exact mem_neighborhood.mpr ⟨v, h hv, e⟩

omit [DecidableEq α] in
theorem avoiding [DecidableRel G.Adj] {W D : Finset α} (sub : W ⊆ D)
    (hi : G.IsIndepSet D) (v : α) (hv : v ∈ D) : v ∉ neighborhood G W := by
  intro h
  obtain ⟨x, hx, e⟩ := mem_neighborhood.mp h
  exact (G.isIndepSet_iff.mp hi) (sub hx) hv e.ne e

theorem neighborhood_charge [DecidableRel G.Adj] {A D : Finset α}
    (hi : G.IsIndepSet D)
    (fav : ∀ v ∈ neighborhood G A \ A, v ∈ D ∨
      ∃ w ∈ D, w ∈ neighborhood G A \ A ∧ G.Adj v w) :
    (neighborhood G (D ∩ A)).card ≤ (internalEdges G (neighborhood G A)).card := by
  have sub : D ∩ A ⊆ D := inter_subset_left
  have st : neighborhood G (D ∩ A) ⊆ neighborhood G A := neighborhood_mono inter_subset_right
  apply charge st
  intro x hx
  by_cases ha : x ∈ A
  · obtain ⟨w, hw, e⟩ := mem_neighborhood.mp hx
    exact ⟨w, mem_neighborhood.mpr ⟨x, ha, e.symm⟩, avoiding sub hi w (sub hw), e.symm⟩
  · rcases fav x (mem_sdiff.mpr ⟨st hx, ha⟩) with hd | ⟨y, hy, hb, e⟩
    · exact False.elim (avoiding sub hi x hd hx)
    · exact ⟨y, (mem_sdiff.mp hb).1, avoiding sub hi y hy, e⟩

theorem internal_charge [DecidableRel G.Adj] {A D : Finset α}
    (nz : ∀ w ∈ A, ∃ x, G.Adj w x) (sub : D ⊆ A) (hi : G.IsIndepSet D)
    (fav : ∀ v ∈ neighborhood G A \ A, v ∈ D ∨
      ∃ w ∈ D, w ∈ neighborhood G A \ A ∧ G.Adj v w) :
    (D ∩ A).card ≤ (internalEdges G (neighborhood G A)).card := by
  have into : neighborhood G A ⊆ A := by
    intro x hx
    by_contra ha
    rcases fav x (mem_sdiff.mpr ⟨hx, ha⟩) with hd | ⟨w, hw, hb, _⟩
    · exact ha (sub hd)
    · exact (mem_sdiff.mp hb).2 (sub hw)
  apply charge
  · intro w hw
    have ha := (mem_inter.mp hw).2
    obtain ⟨x, e⟩ := nz w ha
    exact mem_neighborhood.mpr ⟨x, into (mem_neighborhood.mpr ⟨w, ha, e⟩), e.symm⟩
  · intro w hw
    have ha := (mem_inter.mp hw).2
    obtain ⟨x, e⟩ := nz w ha
    refine ⟨x, mem_neighborhood.mpr ⟨w, ha, e⟩, ?_, e⟩
    intro hx
    exact (G.isIndepSet_iff.mp hi) (mem_inter.mp hw).1 (mem_inter.mp hx).1 e.ne e

theorem arithmetic {w e p : ℕ} (hp : 0 < p)
    (he : e = 0 → w = 0) (hs : w < e + p) : w ≤ min (e * p) (e + p - 1) := by
  refine le_min ?_ (by omega)
  by_cases h : e = 0
  · rw [he h]
    exact Nat.zero_le _
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    rw [Nat.succ_mul, Nat.mul_succ]
    omega

theorem arbitrary_set [Nonempty α] [DecidableRel G.Adj] (A : Finset α)
    (nz : ∀ w ∈ A, ∃ x, G.Adj w x) :
    let e := (internalEdges G (neighborhood G A)).card
    let p := G.pathCoverNumber
    G.indepDominationNumber ≤ (G.induce (↑Aᶜ : Set α)).indepNum + min (e * p) (e + p - 1) := by
  intro e p
  obtain ⟨D, hi, hd, fav⟩ := favor G (neighborhood G A \ A)
  have le : G.indepDominationNumber ≤ D.card :=
    Nat.sInf_le (s := {n | ∃ K : Finset α, G.IsNIndepDominatingSet n K}) ⟨D, hi, hd, rfl⟩
  apply le.trans
  rw [← card_sdiff_add_card_inter D A]
  apply Nat.add_le_add (outside_indep hi)
  have hp : 0 < p := minCover_pos G
  have bound : (neighborhood G (D ∩ A)).card ≤ e := neighborhood_charge hi fav
  apply arithmetic hp
  · intro he
    by_contra bad
    obtain ⟨w, hw⟩ := card_pos.mp (Nat.pos_of_ne_zero bad)
    obtain ⟨x, hx⟩ := nz w (mem_inter.mp hw).2
    have hpos : 0 < (neighborhood G (D ∩ A)).card :=
      card_pos.mpr ⟨x, mem_neighborhood.mpr ⟨w, hw, hx⟩⟩
    omega
  · by_cases sub : D ⊆ A
    · have lim : (D ∩ A).card ≤ e := internal_charge nz sub hi fav
      omega
    · obtain ⟨z, hz, za⟩ := not_subset.mp sub
      have zw : z ∉ D ∩ A := fun h => za (mem_inter.mp h).2
      have dis := avoiding (show D ∩ A ⊆ D from inter_subset_left) hi
      obtain ⟨P, eq, cov⟩ := minCover G
      have hs : (D ∩ A).card < (neighborhood G (D ∩ A)).card + P.card :=
        cover_strict (fun x hx => dis x (mem_inter.mp hx).1)
          (fun x hx y he => mem_neighborhood.mpr ⟨x, hx, he⟩) zw (dis z hz) cov
      have ep : P.card = p := eq
      omega

omit [DecidableEq α] in
theorem hasNeighbor (h : G.Connected) (hn : 1 < Fintype.card α) (w : α) :
    ∃ x, G.Adj w x := by
  let : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨y, ne⟩ := exists_ne w
  obtain ⟨p⟩ := h.preconnected w y
  cases p with
  | nil => exact False.elim (ne rfl)
  | cons e _ => exact ⟨_, e⟩

#print axioms arbitrary_set
end PathExcess

namespace WrittenOnTheWallII.GraphConjecture418b

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 418b](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 3$ vertices,
$$i(G) \le \alpha(G[V - A]) + |E(G[N(A)])| \, p(G),$$
where $i(G)$ is the independent domination number (the minimum size of an independent dominating
set), $\alpha(H)$ is the independence number of $H$, $A$ is the set of vertices of minimum degree,
$N(S)$ is the set of vertices adjacent to a vertex of $S$, and $p(G)$ is the path covering number.
-/
@[category research open, AMS 5]
theorem conjecture418b (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    let A := Finset.univ.filter fun v => G.degree v = G.minDegree
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    G.indepDominationNumber ≤
      (G.induce (↑Aᶜ : Set α)).indepNum + (internalEdges G (N A)).card * G.pathCoverNumber := by
  intro A N
  let : Nonempty α := h.nonempty
  exact le_trans (PathExcess.arbitrary_set (G := G) A
    (fun w _ => PathExcess.hasNeighbor h (by omega) w)) (Nat.add_le_add_left (min_le_left _ _) _)

end WrittenOnTheWallII.GraphConjecture418b

#print axioms WrittenOnTheWallII.GraphConjecture418b.conjecture418b

namespace CenterBound
open SimpleGraph Finset

variable {α : Type*} {G : SimpleGraph α} {x y z : α} {k : ℕ}

theorem edge_dist (e : G.Adj x y) : G.dist x y = 1 := dist_eq_one_iff_adj.mpr e

theorem dist_cast (h : G.Connected) (x y : α) : (G.dist x y : ℕ∞) = G.edist x y :=
  ENat.natCast_toNat (edist_ne_top_iff_reachable.mpr (h.preconnected x y))

theorem small_iff (h : G.Connected) (x : α) (k : ℕ) :
    (∀ y, G.dist x y ≤ k) ↔ G.eccent x ≤ (k : ℕ∞) := by
  constructor
  · intro hx
    rw [eccent_def]
    exact iSup_le fun y => by rw [← dist_cast h x y]; exact ENat.natCast_le_natCast.mpr (hx y)
  · intro hx y
    rw [← ENat.natCast_le_natCast, dist_cast h]
    exact le_trans edist_le_eccent hx

theorem dist_opposite (h : G.Connected) (hf : 1 < G.dist x y) : Gᶜ.Adj x y := by
  exact (G.compl_adj x y).mpr ⟨fun e => by rw [h.dist_eq_zero_iff.mpr e] at hf; omega,
    fun e => by rw [edge_dist e] at hf; omega⟩

theorem dist_skip (h : G.Connected) (hf : 2 < G.dist x y) (e : G.Adj y z) :
    1 < G.dist x z := by
  have bound := h.dist_triangle (u := x) (v := z) (w := y)
  rw [edge_dist e.symm] at bound
  omega

variable [Fintype α]

theorem ecc_le (S : Set α) (hc : ∀ y, ∃ c ∈ S, G.dist c y ≤ k) : G.ecc S ≤ k := by
  classical
  unfold ecc
  dsimp only
  split
  · apply max'_le
    intro d hd
    obtain ⟨v, _, rfl⟩ := mem_image.mp hd
    obtain ⟨c, hcs, hcv⟩ := hc v
    unfold distToSet
    split
    · refine le_trans (min'_le _ (G.dist v c) (mem_image.mpr ⟨c, Set.mem_toFinset.mpr hcs, rfl⟩)) ?_
      exact dist_comm.trans_le hcv
    · exact Nat.zero_le _
  · exact Nat.zero_le _

theorem of_small (h : G.Connected) (small : ∀ y, G.dist x y ≤ k) :
    G.ecc G.center ≤ k := by
  let : Nonempty α := h.nonempty
  obtain ⟨c, hc⟩ := G.center_nonempty
  have lim : G.eccent c ≤ (k : ℕ∞) := by
    rw [(mem_center_iff c).mp hc]
    exact le_trans radius_le_eccent ((small_iff h x k).mp small)
  exact ecc_le G.center (fun y => ⟨c, hc, (small_iff h c k).mpr lim y⟩)

theorem small_center (h : G.Connected) (hk : k < G.ecc G.center)
    (small : ∀ y, G.dist x y ≤ k + 1) : x ∈ G.center := by
  let : Nonempty α := h.nonempty
  obtain ⟨c, hc⟩ := G.center_nonempty
  have big : ¬G.eccent c ≤ (k : ℕ∞) :=
    fun hc' => (Nat.not_le.mpr hk) (of_small h ((small_iff h c k).mpr hc'))
  have lim : (k : ℕ∞) + 1 ≤ G.eccent c := by
    obtain ⟨y, hy⟩ := exists_edist_eq_eccent_of_finite (G := G) c
    rw [← hy, ← dist_cast h] at big ⊢
    exact ENat.natCast_le_natCast.mpr (Nat.lt_of_not_ge (fun hh => big (ENat.natCast_le_natCast.mpr hh)))
  refine (mem_center_iff x).mpr (le_antisymm ?_ radius_le_eccent)
  rw [← (mem_center_iff c).mp hc]
  exact le_trans ((small_iff h x (k+1)).mp small) lim

theorem outside_far (h : G.Connected) (hk : 1 < G.ecc G.center) (hx : x ∉ G.center) :
    ∃ y, 2 < G.dist x y := by
  by_contra hc
  exact hx (small_center h hk (fun y => Nat.le_of_not_gt (fun hf => hc ⟨y, hf⟩)))

theorem outside_witness (h : G.Connected) (hk : 1 < G.ecc G.center) (hx : x ∉ G.center) :
    ∃ y, 2 < G.dist x y ∧ y ∉ G.center := by
  obtain ⟨y, hy⟩ := exists_edist_eq_eccent_of_finite (G := G) x
  have maxd : ∀ t, G.dist x t ≤ G.dist x y := by
    apply (small_iff h x _).mpr
    rw [dist_cast h, hy]
  obtain ⟨t, ht⟩ := outside_far h hk hx
  refine ⟨y, lt_of_lt_of_le ht (maxd t), ?_⟩
  intro cy
  apply hx
  refine (mem_center_iff x).mpr (le_antisymm ?_ radius_le_eccent)
  rw [← hy, edist_comm, ← (mem_center_iff y).mp cy]
  exact edist_le_eccent

theorem two_centers (h : G.Connected)
    (u v : α) (both : ∀ y, G.dist u y ≤ k + 1 ∧ G.dist v y ≤ k + 1 ∧
      (G.dist u y ≤ k ∨ G.dist v y ≤ k)) : G.ecc G.center ≤ k := by
  by_contra hc
  have hk := Nat.lt_of_not_ge hc
  have hu := small_center h hk (x := u) (fun y => (both y).1)
  have hv := small_center h hk (x := v) (fun y => (both y).2.1)
  apply hc
  refine ecc_le G.center fun y => ?_
  rcases (both y).2.2 with l | r
  · exact ⟨u, hu, l⟩
  · exact ⟨v, hv, r⟩

end CenterBound

namespace CenterBound
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} {x y z : α}

theorem extendPair (n : ¬ G.Adj x y) :
    ∃ D : Finset α, x ∈ D ∧ y ∈ D ∧ G.IsIndepSet D ∧ G.IsDominating D ∧
      G.indepDominationNumber ≤ D.card := by
  have hi : G.IsIndepSet (↑({x, y} : Finset α) : Set α) := by
    rw [isIndepSet_iff]
    intro a ha b hb ne e
    simp only [mem_coe, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact ne rfl
    · exact n e
    · exact n e.symm
    · exact ne rfl
  obtain ⟨D, sub, _, ind, dom⟩ := PathExcess.extend (subset_univ {x, y}) hi
  have dd : G.IsDominating D := fun u => dom u (mem_univ _)
  exact ⟨D, sub (by simp), sub (by simp), ind, dd,
    Nat.sInf_le (s := {k | ∃ I : Finset α, G.IsNIndepDominatingSet k I}) ⟨D, ind, dd, rfl⟩⟩

omit [Fintype α] [DecidableEq α] in
theorem inIndependent {D : Finset α} (hi : G.IsIndepSet D) (hx : x ∈ D) (hy : y ∈ D) :
    ¬G.Adj x y := fun e => (G.isIndepSet_iff.mp hi) hx hy e.ne e

variable [DecidableRel G.Adj]

omit [DecidableEq α] in
theorem sw_lower {S : Finset α} {k : ℕ} (hne : S.Nonempty)
    (h : ∀ x ∈ S, k ≤ (S.filter (G.Adj x)).card) : k ≤ G.szekeresWilfNumber := by
  unfold szekeresWilfNumber
  refine le_trans ?_ (le_sup (b := S) (mem_powerset.mpr (subset_univ _)))
  rw [dif_pos hne]
  exact le_inf' hne _ h

omit [Fintype α] in
theorem extra {D S : Finset α} (hi : G.IsIndepSet D) (sub : D ⊆ S)
    (hx : x ∈ D) (hz : z ∈ S) (nz : z ∉ D) (adj : Gᶜ.Adj x z) :
    D.card ≤ (S.filter (Gᶜ.Adj x)).card := by
  have hn : z ∉ D.erase x := fun h => nz (mem_erase.mp h).2
  have he : (insert z (D.erase x)).card = D.card := by
    rw [card_insert_of_notMem hn, card_erase_add_one hx]
  rw [← he]
  apply card_le_card
  intro v hv
  rcases mem_insert.mp hv with rfl | hm
  · exact mem_filter.mpr ⟨hz, adj⟩
  · obtain ⟨ne, hD⟩ := mem_erase.mp hm
    exact mem_filter.mpr ⟨sub hD, (G.compl_adj x v).mpr ⟨Ne.symm ne, inIndependent hi hx hD⟩⟩

omit [DecidableEq α] in
theorem undominated (hc : 1 < G.ecc G.center) :
    ∃ u, u ∉ G.center ∧ (∀ a, G.Adj u a → a ∉ G.center) ∧
    ∀ w, w ∉ G.center → (∀ a, G.Adj w a → a ∉ G.center) →
      (G.neighborFinset u).card ≤ (G.neighborFinset w).card := by
  classical
  let bad := univ.filter fun u : α => u ∉ G.center ∧ ∀ a, G.Adj u a → a ∉ G.center
  have ne : bad.Nonempty := by
    by_contra n
    apply (Nat.not_le.mpr hc)
    apply ecc_le
    intro v
    by_cases h : v ∈ G.center
    · exact ⟨v, h, by rw [dist_self]; omega⟩
    by_contra no
    exact n ⟨v, mem_filter.mpr ⟨mem_univ _, h,
      fun a ha ha' => no ⟨a, ha', (edge_dist ha.symm).le⟩⟩⟩
  obtain ⟨u, hu, minimal⟩ := exists_min_image bad (fun w => (G.neighborFinset w).card) ne
  exact ⟨u, (mem_filter.mp hu).2.1, (mem_filter.mp hu).2.2,
    fun w hw eg => minimal w (mem_filter.mpr ⟨mem_univ _, hw, eg⟩)⟩

omit [DecidableEq α] in
theorem escape {u a y : α} (yout : y ∉ G.center)
    (minimal : ∀ w, w ∉ G.center → (∀ r, G.Adj w r → r ∉ G.center) →
      (G.neighborFinset u).card ≤ (G.neighborFinset w).card)
    (hu : ∀ r, G.Adj u r → r ∉ G.center) (e : G.Adj u a) (hf : 2 < G.dist a y) :
    ∃ b, G.Adj y b ∧ ¬G.Adj u b := by
  by_contra n
  have sub : ∀ b, G.Adj y b → G.Adj u b := fun b hb => by
    by_contra nb
    exact n ⟨b, hb, nb⟩
  have lo := minimal y yout (fun r hr => hu r (sub r hr))
  have ss : G.neighborFinset y ⊂ G.neighborFinset u := by
    refine ⟨fun r hr => (G.mem_neighborFinset u r).mpr
      (sub r ((G.mem_neighborFinset y r).mp hr)), ?_⟩
    intro back
    have ya := (G.mem_neighborFinset y a).mp (back ((G.mem_neighborFinset u a).mpr e))
    rw [edge_dist ya.symm] at hf
    omega
  exact (Nat.not_lt.mpr lo) (card_lt_card ss)


theorem core_bound (h : G.Connected) (hn : 1 < Fintype.card α)
    (hc : 1 < G.ecc G.center) : G.indepDominationNumber ≤ Gᶜ.szekeresWilfNumber := by
  obtain ⟨u, _, hu, minimal⟩ := undominated hc
  let F := univ.filter fun x => ∃ a, G.Adj u a ∧ ¬G.Adj a x
  have fm : ∀ z, z ∈ F ↔ ∃ a, G.Adj u a ∧ ¬G.Adj a z := fun _ =>
    ⟨fun hx => (mem_filter.mp hx).2, fun t => mem_filter.mpr ⟨mem_univ _, t⟩⟩
  have uf : u ∉ F := by
    intro f
    obtain ⟨a, ha, no⟩ := (fm u).mp f
    exact no ha.symm
  have inside : ∀ {D : Finset α} {a}, G.Adj u a → a ∈ D → G.IsIndepSet D → D ⊆ F := by
    intro D a e ha hi x hx
    exact (fm _).mpr ⟨a, e, inIndependent hi ha hx⟩
  obtain ⟨a, ua⟩ := PathExcess.hasNeighbor h hn u
  obtain ⟨y, far, yout⟩ := outside_witness h hc (hu _ ua)
  obtain ⟨b, yb, ub⟩ := escape yout minimal hu ua far
  obtain ⟨Q, uq, bq, qi, _, qsize⟩ := extendPair ub
  have yq : y ∉ Q := fun t => inIndependent qi t bq yb
  have yf : y ∈ F := (fm _).mpr ⟨a, ua, fun ay => by rw [edge_dist ay] at far; omega⟩
  let S := F ∪ Q
  have fs : F ⊆ S := subset_union_left
  have qs : Q ⊆ S := subset_union_right
  refine sw_lower (G := Gᶜ) (S := S) ⟨u, qs uq⟩ ?_
  intro x hx
  by_cases xf : x ∈ F
  · by_cases ux : G.Adj u x
    · obtain ⟨z, fz⟩ := outside_far h hc (hu _ ux)
      have xz : ¬G.Adj x z := fun ez => by rw [edge_dist ez] at fz; omega
      obtain ⟨D, xd, zd, di, _, dsize⟩ := extendPair xz
      obtain ⟨w, zw⟩ := PathExcess.hasNeighbor h hn z
      have xw := dist_opposite h (dist_skip h fz zw)
      have wf : w ∈ F := (fm _).mpr ⟨x, ux, ((G.compl_adj _ _).mp xw).2⟩
      have wd : w ∉ D := fun t => inIndependent di zd t zw
      exact dsize.trans (extra di (Subset.trans (inside ux xd di) fs) xd (fs wf) wd xw)
    · obtain ⟨r, ur, rx⟩ := (fm _).mp xf
      obtain ⟨D, rd, xd, di, _, dsize⟩ := extendPair rx
      have df := inside ur rd di
      have xu : Gᶜ.Adj x u := (G.compl_adj _ _).mpr
        ⟨fun e => uf (e ▸ xf), fun e => ux e.symm⟩
      exact dsize.trans (extra di (Subset.trans df fs) xd (qs uq) (fun t => uf (df t)) xu)
  · have xq := (mem_union.mp hx).resolve_left xf
    have ax : G.Adj a x := by
      by_contra na
      exact xf ((fm _).mpr ⟨a, ua, na⟩)
    have xy : Gᶜ.Adj x y := (G.compl_adj _ _).mpr
      ⟨fun e => xf (e ▸ yf), fun e => by
        have step := h.dist_triangle (u := a) (v := x) (w := y)
        rw [edge_dist ax, edge_dist e] at step
        omega⟩
    exact qsize.trans (extra qi qs xq (fs yf) yq xy)

#print axioms core_bound
end CenterBound

namespace CenterBound
open SimpleGraph Finset

variable {α : Type*} {G : SimpleGraph α} {v x y : α}

structure Ray (G : SimpleGraph α) (v x : α) (f : ℕ → α) : Prop where
  start : f 0 = v
  finish : f (G.dist v x) = x
  step : ∀ i, i < G.dist v x → G.Adj (f i) (f (i+1))

theorem ray (h : G.Connected) (v x : α) : ∃ f, Ray G v x f := by
  obtain ⟨p, eq⟩ := h.exists_walk_length_eq_dist v x
  refine ⟨p.getVert, p.getVert_zero, ?_, ?_⟩
  · rw [← eq, p.getVert_length]
  · exact fun _ hi => p.adj_getVert_succ (eq.symm ▸ hi)

variable {f g : ℕ → α} {i j : ℕ}

theorem Ray.segment (p : Ray G v x f) (h : G.Connected) (hij : i ≤ j)
    (hj : j ≤ G.dist v x) : G.dist (f i) (f j) ≤ j - i := by
  induction j, hij using Nat.le_induction with
  | base => rw [dist_self, Nat.sub_self]
  | succ j hji ih =>
    have step := h.dist_triangle (u := f i) (v := f j) (w := f (j+1))
    rw [edge_dist (p.step j hj)] at step
    have prev := ih (by omega)
    omega

theorem Ray.height (p : Ray G v x f) (h : G.Connected) (hi : i ≤ G.dist v x) :
    G.dist v (f i) = i := by
  have a := p.segment h (Nat.zero_le _) hi
  rw [p.start] at a
  have b := p.segment h hi le_rfl
  rw [p.finish] at b
  have t := h.dist_triangle (u := v) (v := f i) (w := x)
  omega

theorem Ray.rest (p : Ray G v x f) (h : G.Connected) (hi : i ≤ G.dist v x) :
    G.dist (f i) x ≤ G.dist v x - i := by
  have b := p.segment h hi le_rfl
  rw [p.finish] at b
  exact b

theorem Ray.via (p : Ray G v x f) (q : Ray G v y g) (h : G.Connected)
    (hi : i ≤ G.dist v x) (hj : j ≤ G.dist v x) (hy : j ≤ G.dist v y)
    (he : f j = g j) :
    (i ≤ j → G.dist (f i) y ≤ G.dist v y - i) ∧
    (j ≤ i → G.dist (f i) y ≤ i - j + (G.dist v y - j)) := by
  have t := h.dist_triangle (u := f i) (v := f j) (w := y)
  have r := q.rest h hy
  rw [← he] at r
  constructor
  · intro le
    have s := p.segment h le hj
    omega
  · intro le
    have s := p.segment h le hi
    rw [dist_comm] at s
    omega

theorem last_common (p : Ray G v x f) (q : Ray G v y g)
    (hy : G.dist v y ≤ G.dist v x) :
    ∃ j, j ≤ G.dist v x ∧ j ≤ G.dist v y ∧ f j = g j ∧
      ∀ i, j < i → i ≤ G.dist v y → f i ≠ g i := by
  classical
  let I := (Icc 0 (G.dist v y)).filter fun i => f i = g i
  have hne : I.Nonempty := ⟨0, mem_filter.mpr
    ⟨mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩, p.start.trans q.start.symm⟩⟩
  obtain ⟨hj, eq⟩ := mem_filter.mp (I.max'_mem hne)
  have le := (mem_Icc.mp hj).2
  refine ⟨_, le.trans hy, le, eq, ?_⟩
  intro i gt lt ei
  have hi : i ∈ I := mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, lt⟩, ei⟩
  exact (Nat.not_le.mpr gt) (I.le_max' i hi)

theorem centers_of_branches [Fintype α] (h : G.Connected) (p : Ray G v x f)
    (far : ∀ y, G.dist v y ≤ G.dist v x) (k : ℕ)
    (cost : ∀ y, ∀ g, Ray G v y g → ∀ j, j ≤ G.dist v y →
      (∀ i, j < i → i ≤ G.dist v y → f i ≠ g i) →
      G.dist v x + G.dist v y ≤ 2 * k + 1 + 2 * j) :
    G.ecc G.center ≤ k := by
  by_cases near : G.dist v x ≤ k
  · exact of_small h (fun y => (far y).trans near)
  let i := G.dist v x - k
  refine two_centers h (f i) (f (i-1)) fun y => ?_
  obtain ⟨g, q⟩ := ray h v y
  have hy := far y
  obtain ⟨j, jx, jy, eq, dis⟩ := last_common p q hy
  have lim := cost y g q j jy dis
  have pi : i ≤ G.dist v x := Nat.sub_le _ _
  have pi' : i - 1 ≤ G.dist v x := le_trans (Nat.sub_le _ _) pi
  obtain ⟨li, ri⟩ := p.via q h pi jx jy eq
  obtain ⟨li', ri'⟩ := p.via q h pi' jx jy eq
  dsimp only [i] at *
  omega

end CenterBound

namespace CenterBound
open SimpleGraph Finset

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α} {v x y : α}
  {f g : ℕ → α} {j L : ℕ} {D : Finset α}

def gaps (f : ℕ → α) (D : Finset α) (L n : ℕ) : Finset ℕ :=
  (Icc L n).filter fun i => f i ∉ D

theorem gap_count (p : Ray G v x f) (hi : G.IsIndepSet D) (L : ℕ) :
    G.dist v x + 1 ≤ L + 2 * (gaps f D L (G.dist v x)).card + 1 ∧
    (f L ∉ D → G.dist v x + 1 ≤ L + 2 * (gaps f D L (G.dist v x)).card) := by
  let T := (Icc L (G.dist v x)).filter fun i => f i ∈ D
  have cnt : T.card + (gaps f D L (G.dist v x)).card = G.dist v x + 1 - L := by
    unfold T gaps
    rw [card_filter_add_card_filter_not, Nat.card_Icc]
  have le : (T.erase L).card ≤ (gaps f D L (G.dist v x)).card := by
    apply card_le_card_of_injOn (fun i => i - 1)
    · intro i hm
      obtain ⟨ne, inn⟩ := mem_erase.mp hm
      obtain ⟨hit, fv⟩ := mem_filter.mp inn
      obtain ⟨lo, up⟩ := mem_Icc.mp hit
      change i - 1 ∈ gaps f D L (G.dist v x)
      have e := p.step (i-1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at e
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
        fun hh => inIndependent hi hh fv e⟩
    · intro a ha b hb he
      obtain ⟨na, ht⟩ := mem_erase.mp ha
      obtain ⟨nb, hu⟩ := mem_erase.mp hb
      have la := (mem_Icc.mp (mem_filter.mp ht).1).1
      have lb := (mem_Icc.mp (mem_filter.mp hu).1).1
      change a - 1 = b - 1 at he
      omega
  by_cases hl : L ∈ T
  · have eq := card_erase_add_one hl
    exact ⟨by omega, fun hn => False.elim (hn (mem_filter.mp hl).2)⟩
  · rw [erase_eq_of_notMem hl] at le
    exact ⟨by omega, fun _ => by omega⟩

theorem gap_image (p : Ray G v x f) (h : G.Connected) (D : Finset α) (L : ℕ) :
    ((gaps f D L (G.dist v x)).image f).card = (gaps f D L (G.dist v x)).card := by
  apply card_image_of_injOn
  intro i hi k hk eq
  have a := p.height h (mem_Icc.mp (mem_filter.mp hi).1).2
  have b := p.height h (mem_Icc.mp (mem_filter.mp hk).1).2
  rw [eq] at a
  exact a.symm.trans b

theorem gap_disjoint (p : Ray G v x f) (q : Ray G v y g) (h : G.Connected)
    (cut : ∀ i, j < i → i ≤ G.dist v y → f i ≠ g i)
    (D : Finset α) (hl : j < L) :
    Disjoint ((gaps f D L (G.dist v x)).image f) ((gaps g D L (G.dist v y)).image g) := by
  rw [Finset.disjoint_left]
  intro b hb hb'
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hb
  obtain ⟨k, hk, eq⟩ := mem_image.mp hb'
  have a := p.height h (mem_Icc.mp (mem_filter.mp hi).1).2
  obtain ⟨kl, ku⟩ := mem_Icc.mp (mem_filter.mp hk).1
  have b := q.height h ku
  rw [eq] at b
  have e := a.symm.trans b
  clear b
  subst k
  exact cut _ (hl.trans_le kl) ku eq.symm

variable [Fintype α] [DecidableRel G.Adj]

def others (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) : Finset α :=
  univ.filter (Gᶜ.Adj v)

theorem mem_others {u : α} : u ∈ others G v ↔ Gᶜ.Adj v u :=
  ⟨fun a => (mem_filter.mp a).2, fun a => mem_filter.mpr ⟨mem_univ _, a⟩⟩

theorem gap_subset (p : Ray G v x f) (h : G.Connected) (D : Finset α) (hl : 2 ≤ L) :
    (gaps f D L (G.dist v x)).image f ⊆ others G v \ D := by
  intro a ha
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨hit, ni⟩ := mem_filter.mp hi
  obtain ⟨lo, up⟩ := mem_Icc.mp hit
  exact mem_sdiff.mpr ⟨mem_others.mpr (dist_opposite h (by rw [p.height h up]; omega)), ni⟩

theorem gap_limit (hi : G.IsIndepSet D) (dv : v ∈ D)
    (size : G.indepDominationNumber ≤ D.card) :
    (others G v \ D).card + G.indepDominationNumber ≤ (others G v).card + 1 := by
  have sub : D.erase v ⊆ others G v := by
    intro w hw
    obtain ⟨ne, wd⟩ := mem_erase.mp hw
    exact mem_others.mpr ((G.compl_adj _ _).mpr ⟨Ne.symm ne, inIndependent hi dv wd⟩)
  have dt : D.erase v ⊆ others G v ∩ D := by
    intro w hw
    exact mem_inter.mpr ⟨sub hw, (mem_erase.mp hw).2⟩
  have hc := card_le_card dt
  have sg := card_erase_add_one dv
  have eq := card_sdiff_add_card_inter (others G v) D
  omega

theorem gap_total (p : Ray G v x f) (q : Ray G v y g) (h : G.Connected)
    (cut : ∀ i, j < i → i ≤ G.dist v y → f i ≠ g i)
    (hl : j < L) (h2 : 2 ≤ L) (hi : G.IsIndepSet D) (dv : v ∈ D)
    (size : G.indepDominationNumber ≤ D.card) :
    (gaps f D L (G.dist v x)).card + (gaps g D L (G.dist v y)).card +
      G.indepDominationNumber ≤ (others G v).card + 1 := by
  rw [← gap_image p h D L, ← gap_image q h D L, ← card_union_of_disjoint (gap_disjoint p q h cut D hl)]
  have sub := union_subset (gap_subset p h D h2) (gap_subset q h D h2)
  exact le_trans (Nat.add_le_add_right (card_le_card sub) _) (gap_limit hi dv size)

end CenterBound

namespace CenterBound
open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {v x y : α} {f g : ℕ → α} {j : ℕ}

theorem branch_cost (h : G.Connected) (p : Ray G v x f) (q : Ray G v y g)
    (hy : G.dist v y ≤ G.dist v x)
    (cut : ∀ i, j < i → i ≤ G.dist v y → f i ≠ g i) :
    G.dist v x + G.dist v y ≤
      2 * max 2 ((others G v).card + 2 - G.indepDominationNumber) + 1 + 2 * j := by
  let L := max 2 (j + 1)
  have hl : j < L := Nat.lt_of_succ_le (le_max_right _ _)
  have h2 : 2 ≤ L := le_max_left _ _
  have lim : L ≤ j + 2 := max_le (by omega) (by omega)
  by_cases long : L + 1 ≤ G.dist v x
  · have nf : ¬ G.Adj v (f (L + 1)) := by
      intro e
      have eq := p.height h long
      rw [edge_dist e] at eq
      omega
    obtain ⟨D, dv, df, hi, _, size⟩ := extendPair nf
    have no : f L ∉ D := fun t => inIndependent hi t df (p.step L long)
    have sx := (gap_count p hi L).2 no
    have sy := (gap_count q hi L).1
    have total := gap_total p q h cut hl h2 hi dv size
    omega
  · omega

theorem eccentricity_estimate (h : G.Connected) (v : α) :
    G.ecc G.center ≤ max 2 ((others G v).card + 2 - G.indepDominationNumber) := by
  obtain ⟨x, _, mx⟩ := exists_max_image univ (G.dist v) ⟨v, mem_univ _⟩
  have far := fun y => mx y (mem_univ y)
  obtain ⟨f, p⟩ := ray h v x
  exact centers_of_branches h p far _ (fun y _ q _ _ cut =>
    branch_cost h p q (far y) cut)

theorem boundary (G : SimpleGraph α) [DecidableRel G.Adj] (v : α) :
    G.indepDominationNumber ≤ (others G v).card + 1 := by
  have no : ¬G.Adj v v := fun e => e.ne rfl
  obtain ⟨D, dv, _, hi, _, size⟩ := extendPair no
  have lim := gap_limit hi dv size
  omega

theorem select_root (h : G.Connected) :
    ∃ v, (others G v).card ≤ Gᶜ.szekeresWilfNumber := by
  let : Nonempty α := h.nonempty
  obtain ⟨v, _, mn⟩ := exists_min_image univ (fun w => (others G w).card) univ_nonempty
  exact ⟨v, sw_lower (G := Gᶜ) (S := univ) univ_nonempty mn⟩

theorem main (h : G.Connected) (hn : 1 < Fintype.card α) :
    G.indepDominationNumber + G.ecc G.center ≤ Gᶜ.szekeresWilfNumber + 2 := by
  obtain ⟨v, hv⟩ := select_root h
  have lim := boundary G v
  have est := eccentricity_estimate h v
  by_cases critical : 1 < G.ecc G.center
  · have extra := core_bound h hn critical
    omega
  · omega

#print axioms eccentricity_estimate
#print axioms main
end CenterBound

namespace WrittenOnTheWallII.GraphConjecture434e

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 434e](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 3$ vertices,
$$i(G) \le \mathrm{SW}(G^c) - \operatorname{ecc}(C) + 2,$$
where $i(G)$ is the independent domination number (the minimum size of an independent dominating
set), $G^c$ is the complement of $G$, $\mathrm{SW}(H)$ is the Szekeres–Wilf number (the largest
minimum degree of a subgraph of $H$), $C$ is the center of $G$, and $\operatorname{ecc}(C)$ is the
largest distance from a vertex to $C$.
-/
@[category research open, AMS 5]
theorem conjecture434e (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    (G.indepDominationNumber : ℤ) ≤ Gᶜ.szekeresWilfNumber - ecc G G.center + 2 := by
  have lim := CenterBound.main h (by omega)
  omega

end WrittenOnTheWallII.GraphConjecture434e

#print axioms WrittenOnTheWallII.GraphConjecture434e.conjecture434e

namespace PackingBound
open SimpleGraph Finset CenterBound

variable {α : Type*} {G : SimpleGraph α} {P D : Finset α}

def Separated (G : SimpleGraph α) (P : Finset α) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, ∀ x y, G.Adj p x → G.Adj q y → (x = y ∨ G.Adj x y) → p = q

theorem Separated.independent (sep : Separated G P) : G.IsIndepSet P := by
  rw [isIndepSet_iff]
  intro p hp q hq ne e
  exact ne (sep p hp q hq q p e e.symm (Or.inr e.symm))

theorem one_support [DecidableRel G.Adj] (sep : Separated G P) (x : α) :
    (P.filter (G.Adj x)).card ≤ 1 := by
  rw [card_le_one]
  intro p hp q hq
  obtain ⟨inP, xp⟩ := mem_filter.mp hp
  obtain ⟨inQ, xq⟩ := mem_filter.mp hq
  exact sep p inP q inQ x x xp.symm xq.symm (Or.inl rfl)

def closed (G : SimpleGraph α) (B : Set α) : Set α := B ∪ {v | ∃ u ∈ B, G.Adj u v}

theorem representative (G : SimpleGraph α) (B : Set α)
    (c : (G.induce (closed G B)).ConnectedComponent) :
    ∃ p : closed G B, (p : α) ∈ B ∧ (G.induce (closed G B)).connectedComponentMk p = c := by
  induction c using ConnectedComponent.ind with
  | _ x =>
    rcases x.property with h | ⟨p, hp, e⟩
    · exact ⟨x, h, rfl⟩
    · let b : closed G B := ⟨p, Or.inl hp⟩
      have a : (G.induce (closed G B)).Adj b x := e
      exact ⟨b, hp, ConnectedComponent.sound a.reachable⟩

variable [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem pack (G : SimpleGraph α) (B : Set α) (ne : B.Nonempty) :
    ∃ P : Finset α, P.Nonempty ∧ (∀ p ∈ P, p ∈ B) ∧ Separated G P ∧
      Nat.card (G.induce (closed G B)).ConnectedComponent ≤ P.card := by
  classical
  let H := G.induce (closed G B)
  let f : H.ConnectedComponent → closed G B :=
    fun c => Classical.choose (representative G B c)
  have good : ∀ c, (f c : α) ∈ B ∧ H.connectedComponentMk (f c) = c :=
    fun c => Classical.choose_spec (representative G B c)
  let P := univ.filter fun x : α => ∃ c, (f c : α) = x
  have hit : ∀ c, (f c : α) ∈ P := fun c => mem_filter.mpr ⟨mem_univ _, c, rfl⟩
  obtain ⟨z, hz⟩ := ne
  let zp : closed G B := ⟨z, Or.inl hz⟩
  refine ⟨P, ⟨_, hit (H.connectedComponentMk zp)⟩, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨c, rfl⟩ := (mem_filter.mp hp).2
    exact (good c).1
  · intro p hp q hq x y px qy cross
    obtain ⟨c, rfl⟩ := (mem_filter.mp hp).2
    obtain ⟨d, rfl⟩ := (mem_filter.mp hq).2
    let u : closed G B := ⟨x, Or.inr ⟨_, (good c).1, px⟩⟩
    let v : closed G B := ⟨y, Or.inr ⟨_, (good d).1, qy⟩⟩
    have pu : H.Adj (f c) u := px
    have qv : H.Adj (f d) v := qy
    have uv : H.connectedComponentMk u = H.connectedComponentMk v := by
      rcases cross with e | e
      · exact congrArg H.connectedComponentMk (Subtype.ext e)
      · exact ConnectedComponent.sound (show H.Adj u v from e).reachable
    have eq : c = d := (good c).2.symm.trans ((ConnectedComponent.sound pu.reachable).trans
      (uv.trans ((ConnectedComponent.sound qv.reachable).symm.trans (good d).2)))
    rw [eq]
  · let g : H.ConnectedComponent → P := fun c => ⟨_, hit c⟩
    have inj : Function.Injective g := by
      intro c d e
      have he : f c = f d := Subtype.ext (congrArg (fun t : P => (t : α)) e)
      exact (good c).2.symm.trans ((congrArg H.connectedComponentMk he).trans (good d).2)
    have le := Nat.card_le_card_of_injective g inj
    rw [Nat.card_eq_fintype_card (α := ↥P), Fintype.card_coe] at le
    exact le

theorem avoid (sep : Separated G P) (nz : ∀ p ∈ P, ∃ y, G.Adj p y) :
    ∃ D : Finset α, G.IsIndepSet D ∧ G.IsDominating D ∧ Disjoint D P ∧
      G.indepDominationNumber ≤ D.card := by
  let f (p : α) := if hp : p ∈ P then Classical.choose (nz p hp) else p
  have good : ∀ p ∈ P, G.Adj p (f p) := by
    intro p hp
    dsimp only [f]
    rw [dif_pos hp]
    exact Classical.choose_spec (nz p hp)
  have hi : G.IsIndepSet (↑(P.image f) : Set α) := by
    rw [isIndepSet_iff]
    intro x hx y hy ne e
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hy
    have eq := sep p hp q hq _ _ (good p hp) (good q hq) (Or.inr e)
    exact ne (congrArg f eq)
  obtain ⟨D, sub, _, di, dd⟩ := PathExcess.extend (subset_univ _) hi
  have dom : G.IsDominating D := fun v => dd v (mem_univ _)
  refine ⟨D, di, dom, ?_, Nat.sInf_le (s := {n | ∃ I : Finset α, G.IsNIndepDominatingSet n I})
    ⟨D, di, dom, rfl⟩⟩
  rw [Finset.disjoint_left]
  intro p pd hp
  exact inIndependent di pd (sub (mem_image.mpr ⟨p, hp, rfl⟩)) (good p hp)

end PackingBound

namespace PackingBound
open SimpleGraph Finset CenterBound

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {P D E : Finset α} {b : α}

theorem replace (sep : Separated G P) (hb : b ∈ P)
    (di : G.IsIndepSet D) (dd : G.IsDominating D) (dp : Disjoint D P) :
    let X := D.filter (G.Adj b)
    ∃ E : Finset α, Disjoint (D ∪ P) E ∧ G.IsIndepSet E ∧
      (∀ e ∈ E, ∀ p ∈ P, ¬G.Adj p e) ∧
      (∀ e ∈ E, ∀ d ∈ D, G.Adj e d → d ∈ X) ∧
      G.indepDominationNumber + X.card ≤ D.card + 1 + E.card := by
  intro X
  let J := insert b (D \ X)
  have bj : b ∈ J := mem_insert_self _ _
  have bd : b ∉ D := fun h => Finset.disjoint_left.mp dp h hb
  have no : ∀ z ∈ D \ X, ¬G.Adj b z := by
    intro z hz e
    obtain ⟨dz, nx⟩ := mem_sdiff.mp hz
    exact nx (mem_filter.mpr ⟨dz, e⟩)
  have ji : G.IsIndepSet J := by
    rw [isIndepSet_iff]
    intro x hx y hy ne e
    rcases mem_insert.mp hx with rfl | sx
    · rcases mem_insert.mp hy with rfl | sy
      · exact ne rfl
      · exact no _ sy e
    · rcases mem_insert.mp hy with rfl | sy
      · exact no _ sx e.symm
      · exact inIndependent di (mem_sdiff.mp sx).1 (mem_sdiff.mp sy).1 e
  obtain ⟨K, sub, _, ki, kd⟩ := PathExcess.extend (subset_univ J) ji
  let E := K \ J
  have ek : E ⊆ K := sdiff_subset
  have nb : ∀ z ∈ E, ¬G.Adj b z := fun z hz => inIndependent ki (sub bj) (ek hz)
  have ed : ∀ z ∈ E, z ∉ D := by
    intro z hz zd
    exact (mem_sdiff.mp hz).2 (mem_insert_of_mem (mem_sdiff.mpr
      ⟨zd, fun zx => nb _ hz (mem_filter.mp zx).2⟩))
  have into : ∀ e ∈ E, ∀ d ∈ D, G.Adj e d → d ∈ X := by
    intro e he d hd adj
    by_contra nx
    exact inIndependent ki (ek he) (sub (mem_insert_of_mem (mem_sdiff.mpr ⟨hd, nx⟩))) adj
  have link : ∀ e ∈ E, ∃ d, G.Adj b d ∧ G.Adj e d := by
    intro e he
    rcases dd e with h | ⟨d, hd, a⟩
    · exact False.elim (ed _ he h)
    · exact ⟨d, (mem_filter.mp (into e he d hd a)).2, a⟩
  have split : Disjoint (D ∪ P) E := by
    rw [Finset.disjoint_left]
    intro e hu he
    rcases mem_union.mp hu with hd | hp
    · exact ed _ he hd
    · obtain ⟨d, bd', e'⟩ := link e he
      have eq := sep b hb e hp d d bd' e' (Or.inl rfl)
      exact (mem_sdiff.mp he).2 (eq ▸ bj)
  refine ⟨E, split, ?_, ?_, into, ?_⟩
  · rw [isIndepSet_iff]
    intro x hx y hy _
    exact inIndependent ki (ek hx) (ek hy)
  · intro e he p hp pe
    obtain ⟨d, bd', ed'⟩ := link e he
    have eq := sep b hb p hp d e bd' pe (Or.inr ed'.symm)
    exact nb _ he (eq ▸ pe)
  · have dom : G.IsDominating K := fun v => kd v (mem_univ _)
    have size : G.indepDominationNumber ≤ K.card :=
      Nat.sInf_le (s := {n | ∃ I : Finset α, G.IsNIndepDominatingSet n I}) ⟨K, ki, dom, rfl⟩
    have a : E.card + J.card = K.card := card_sdiff_add_card_eq_card sub
    have c : (D \ X).card + X.card = D.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    have j : J.card ≤ (D \ X).card + 1 := card_insert_le _ _
    omega

omit [Fintype α] in
theorem degree_estimate (sep : Separated G P) (di : G.IsIndepSet D) (ei : G.IsIndepSet E)
    (ep : ∀ e ∈ E, ∀ p ∈ P, ¬G.Adj p e)
    (into : ∀ e ∈ E, ∀ d ∈ D, G.Adj e d → d ∈ D.filter (G.Adj b))
    (best : ∀ p ∈ P, (D.filter (G.Adj p)).card ≤ (D.filter (G.Adj b)).card) :
    ∀ x ∈ D ∪ P ∪ E, ((D ∪ P ∪ E).filter (G.Adj x)).card ≤
      max (D.filter (G.Adj b)).card (1 + E.card) := by
  intro x hx
  rcases mem_union.mp hx with h | xe
  · rcases mem_union.mp h with xd | xp
    · apply le_trans _ (le_max_right _ _)
      have sub : (D ∪ P ∪ E).filter (G.Adj x) ⊆ P.filter (G.Adj x) ∪ E := by
        intro y hy
        obtain ⟨hu, a⟩ := mem_filter.mp hy
        rcases mem_union.mp hu with u | e
        · rcases mem_union.mp u with d | p
          · exact False.elim (inIndependent di xd d a)
          · exact mem_union_left _ (mem_filter.mpr ⟨p, a⟩)
        · exact mem_union_right _ e
      exact (card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (one_support sep x) _))
    · refine le_trans ?_ (le_max_left _ _)
      refine le_trans (card_le_card ?_) (best x xp)
      intro y hy
      obtain ⟨hu, a⟩ := mem_filter.mp hy
      rcases mem_union.mp hu with u | e
      · rcases mem_union.mp u with d | p
        · exact mem_filter.mpr ⟨d, a⟩
        · exact False.elim (inIndependent sep.independent xp p a)
      · exact False.elim (ep y e x xp a)
  · refine le_trans (card_le_card ?_) (le_max_left _ _)
    intro y hy
    obtain ⟨hu, a⟩ := mem_filter.mp hy
    rcases mem_union.mp hu with u | e
    · rcases mem_union.mp u with d | p
      · exact into x xe y d a
      · exact False.elim (ep x xe y p a.symm)
    · exact False.elim (inIndependent ei xe e a)

end PackingBound

namespace PackingBound
open SimpleGraph Finset CenterBound

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

theorem sw_complement {S : Finset α} {m : ℕ} (ne : S.Nonempty)
    (lim : ∀ x ∈ S, (S.filter (G.Adj x)).card ≤ m) :
    S.card ≤ Gᶜ.szekeresWilfNumber + 1 + m := by
  have aux : S.card - (1 + m) ≤ Gᶜ.szekeresWilfNumber := by
    refine sw_lower (G := Gᶜ) ne ?_
    intro x hx
    have sub : S ⊆ insert x (S.filter (G.Adj x) ∪ S.filter (Gᶜ.Adj x)) := by
      intro y hy
      by_cases e : y = x
      · exact mem_insert.mpr (Or.inl e)
      refine mem_insert_of_mem ?_
      by_cases a : G.Adj x y
      · exact mem_union_left _ (mem_filter.mpr ⟨hy, a⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hy, (G.compl_adj x y).mpr ⟨Ne.symm e, a⟩⟩)
    have bound := (card_le_card sub).trans (card_insert_le _ _)
    have c := card_union_le (S.filter (G.Adj x)) (S.filter (Gᶜ.Adj x))
    have h := lim x hx
    omega
  omega

theorem packing {P : Finset α} (ne : P.Nonempty) (sep : Separated G P)
    (nz : ∀ p ∈ P, ∃ y, G.Adj p y) :
    G.indepDominationNumber + P.card ≤ Gᶜ.szekeresWilfNumber + 2 := by
  obtain ⟨D, di, dd, dp, size⟩ := avoid sep nz
  obtain ⟨b, hb, best⟩ := exists_max_image P (fun v => (D.filter (G.Adj v)).card) ne
  obtain ⟨E, dis, ei, ep, into, count⟩ := replace sep hb di dd dp
  have ns : (D ∪ P ∪ E).Nonempty := ⟨b, mem_union_left _ (mem_union_right _ hb)⟩
  have lim := sw_complement ns (degree_estimate sep di ei ep into best)
  rw [card_union_of_disjoint dis, card_union_of_disjoint dp] at lim
  omega

theorem arbitrary_set (B : Set α) (ne : B.Nonempty) (nz : ∀ p ∈ B, ∃ y, G.Adj p y) :
    G.indepDominationNumber + Nat.card (G.induce (closed G B)).ConnectedComponent ≤
    Gᶜ.szekeresWilfNumber + 2 := by
  obtain ⟨P, hP, sub, sep, ct⟩ := pack G B ne
  exact (Nat.add_le_add_left ct _).trans (packing hP sep (fun p hp => nz p (sub p hp)))

#print axioms packing
#print axioms arbitrary_set
end PackingBound

namespace WrittenOnTheWallII.GraphConjecture434d

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 434d](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 3$ vertices,
$$i(G) \le \mathrm{SW}(G^c) - c(G[N[B]]) + 2,$$
where $i(G)$ is the independent domination number (the minimum size of an independent dominating
set), $G^c$ is the complement of $G$, $\mathrm{SW}(H)$ is the Szekeres–Wilf number (the largest
minimum degree of a subgraph of $H$), $B$ is the set of vertices of maximum eccentricity, $N[B]$ is
the closed neighbourhood of $B$, and $c(H)$ is the number of connected components of $H$.
-/
@[category research open, AMS 5]
theorem conjecture434d (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    let B := maxEccentricityVertices G
    let NB : Set α := B ∪ {v | ∃ u ∈ B, G.Adj u v}
    (G.indepDominationNumber : ℤ) ≤
      Gᶜ.szekeresWilfNumber - Nat.card (G.induce NB).ConnectedComponent + 2 := by
  intro B NB
  let : Nonempty α := h.nonempty
  have ne : B.Nonempty := exists_eccent_eq_ediam_of_finite (G := G)
  have lim : G.indepDominationNumber + Nat.card (G.induce NB).ConnectedComponent ≤
      Gᶜ.szekeresWilfNumber + 2 :=
    PackingBound.arbitrary_set B ne (fun p _ => PathExcess.hasNeighbor h (by omega) p)
  omega

end WrittenOnTheWallII.GraphConjecture434d

#print axioms WrittenOnTheWallII.GraphConjecture434d.conjecture434d

