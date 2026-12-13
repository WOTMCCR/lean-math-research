import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Domination
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace Root392
open SimpleGraph Finset

def internalN (x : Fin 9) : Finset (Fin 9) :=
  match x.val with
  | 0 => {4, 5}
  | 1 => {5, 6, 8}
  | 2 => {6, 7, 8}
  | 3 => {6, 7, 8}
  | 4 => {0, 7}
  | 5 => {0, 1}
  | 6 => {1, 2, 3}
  | 7 => {2, 3, 4}
  | _ => {1, 2, 3}

def mate (i : Fin 4) : Fin 4 :=
  match i.val with
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | _ => 1

abbrev V (k : ℕ) := Fin 4 ⊕ (Fin k × Fin 9)

variable {k : ℕ}

def core (k : ℕ) (x : Fin 4) : V k := Sum.inl x

def copy (i : Fin k) : Fin 9 ↪ V k :=
  ⟨fun x => Sum.inr (i, x), fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2⟩

def ports (k : ℕ) : Fin k ↪ V k :=
  ⟨fun i => Sum.inr (i, (0 : Fin 9)), fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).1⟩

def rel : V k → V k → Prop
  | Sum.inl a, Sum.inl b => b = mate a
  | Sum.inl a, Sum.inr p => a.val < 2 ∧ p.2 = 0
  | Sum.inr p, Sum.inl a => a.val < 2 ∧ p.2 = 0
  | Sum.inr p, Sum.inr q => p.1 = q.1 ∧ q.2 ∈ internalN p.2

instance decideRel : DecidableRel (@rel k) := by
  intro x y
  cases x <;> cases y <;> unfold rel <;> infer_instance

def G (k : ℕ) : SimpleGraph (V k) where
  Adj := rel
  symm := by
    constructor
    rintro (a|⟨i,x⟩) (b|⟨j,y⟩) h
    · exact (show ∀ a b : Fin 4, b = mate a → a = mate b by decide) a b h
    · exact h
    · exact h
    · exact ⟨h.1.symm, (show ∀ x y : Fin 9, y ∈ internalN x → x ∈ internalN y by decide) x y h.2⟩
  loopless := by
    constructor
    rintro (a|⟨i,x⟩)
    · exact (show ∀ a : Fin 4, ¬a = mate a by decide) a
    · exact fun h => (show ∀ x : Fin 9, x ∉ internalN x by decide) x h.2

instance decideAdj : DecidableRel (G k).Adj := decideRel

theorem order (k : ℕ) : Fintype.card (V k) = 4 + k * 9 := by
  simp [V]

theorem connected (hk : 0 < k) : (G k).Connected := by
  have reach : ∀ v : V k, (G k).Reachable (core k 0) v := by
    have at0 (i : Fin k) : (G k).Reachable (core k 0) (copy i 0) :=
      (show (G k).Adj (core k 0) (copy i 0) from ⟨by decide, rfl⟩).reachable
    have at1 : (G k).Reachable (core k 0) (core k 1) :=
      (at0 ⟨0, hk⟩).trans (show (G k).Adj (copy ⟨0, hk⟩ 0) (core k 1) from ⟨by decide, rfl⟩).reachable
    rintro (a|⟨i,x⟩)
    · fin_cases a
      · exact Reachable.refl _
      · exact at1
      · exact (show (G k).Adj (core k 0) (core k 2) from rfl).reachable
      · exact at1.trans (show (G k).Adj (core k 1) (core k 3) from rfl).reachable
    · have step {a b : Fin 9} (h : (G k).Reachable (core k 0) (copy i a))
          (e : b ∈ internalN a) : (G k).Reachable (core k 0) (copy i b) :=
        h.trans (show (G k).Adj (copy i a) (copy i b) from ⟨rfl, e⟩).reachable
      have r4 := step (b := 4) (at0 i) (by decide)
      have r5 := step (b := 5) (at0 i) (by decide)
      have r1 := step (b := 1) r5 (by decide)
      have r7 := step (b := 7) r4 (by decide)
      fin_cases x
      · exact at0 i
      · exact r1
      · exact step (b := 2) r7 (by decide)
      · exact step (b := 3) r7 (by decide)
      · exact r4
      · exact r5
      · exact step (b := 6) r1 (by decide)
      · exact r7
      · exact step (b := 8) r1 (by decide)
  exact (connected_iff (G k)).mpr ⟨fun x y => (reach x).symm.trans (reach y), ⟨core k 0⟩⟩

def hubs (k : ℕ) : Finset (V k) := {core k 0, core k 1}
def leaves (k : ℕ) : Finset (V k) := {core k 2, core k 3}

theorem card_hubs (k : ℕ) : (hubs k).card = 2 := by
  simp [hubs, core]

theorem card_leaves (k : ℕ) : (leaves k).card = 2 := by
  simp [leaves, core]

theorem core_mem (a : Fin 4) : core k a ∈ hubs k ↔ a.val < 2 := by
  fin_cases a <;> simp [hubs, core]

theorem copy_apply (i : Fin k) (x : Fin 9) : copy i x = Sum.inr (i, x) := rfl

theorem ports_apply (i : Fin k) : ports k i = Sum.inr (i, 0) := rfl

theorem mem_copy {x : Fin 9} {i j : Fin k} {D : Finset (Fin 9)} :
    copy i x ∈ D.map (copy j) ↔ i = j ∧ x ∈ D := by
  simp [copy_apply, eq_comm, and_comm]

theorem nh_core (k : ℕ) (a : Fin 4) :
    (G k).neighborFinset (core k a) =
      {core k (mate a)} ∪ (if a.val < 2 then univ.map (ports k) else ∅) := by
  ext v
  rw [mem_neighborFinset]
  rcases v with b|⟨i,x⟩
  · by_cases h : a.val < 2 <;> simp [G, rel, core, h, ports]
  · by_cases h : a.val < 2 <;> simp [G, rel, core, h, ports_apply, eq_comm]

theorem nh_copy (i : Fin k) (x : Fin 9) :
    (G k).neighborFinset (copy i x) =
      (internalN x).map (copy i) ∪ (if x = 0 then hubs k else ∅) := by
  ext v
  rw [mem_neighborFinset]
  rcases v with a|⟨j,y⟩
  · change (a.val < 2 ∧ x = 0) ↔ core k a ∈ _
    rw [mem_union]
    have h : core k a ∉ (internalN x).map (copy i) := by simp [core, copy]
    rw [or_iff_right h]
    by_cases h0 : x = 0 <;> simp [h0, core_mem]
  · change (i = j ∧ y ∈ internalN x) ↔ copy j y ∈ _
    rw [mem_union, mem_copy]
    have h : copy j y ∉ hubs k := by simp [hubs, core, copy]
    by_cases h0 : x = 0
    · rw [if_pos h0, or_iff_left h, eq_comm]
    · rw [if_neg h0, or_iff_left (notMem_empty _), eq_comm]

theorem deg_core (k : ℕ) (a : Fin 4) :
    (G k).degree (core k a) = if a.val < 2 then k + 1 else 1 := by
  rw [← card_neighborFinset_eq_degree, nh_core]
  by_cases h : a.val < 2
  · have hd : Disjoint {core k (mate a)} (univ.map (ports k)) := by
      simp [core, ports]
    rw [if_pos h, if_pos h, card_union_of_disjoint hd]
    simp [add_comm]
  · simp [h]

theorem deg_copy (i : Fin k) (x : Fin 9) :
    (G k).degree (copy i x) = if x = 0 then 4 else if x = 4 ∨ x = 5 then 2 else 3 := by
  rw [← card_neighborFinset_eq_degree, nh_copy]
  have hd : Disjoint ((internalN x).map (copy i)) (hubs k) := by
    simp [hubs, core, copy]
  by_cases h : x = 0
  · rw [if_pos h, if_pos h, card_union_of_disjoint hd, card_map, card_hubs, h]
    decide
  · rw [if_neg h, if_neg h, union_empty, card_map]
    exact (show ∀ x : Fin 9, x ≠ 0 → (internalN x).card = if x = 4 ∨ x = 5 then 2 else 3 by decide) x h

theorem minimum (k : ℕ) : (G k).minDegree = 1 := by
  apply le_antisymm
  · exact ((G k).minDegree_le_degree (core k 2)).trans (by rw [deg_core, if_neg (by decide)])
  · apply (G k).le_minDegree_of_forall_le_degree
    rintro (a|⟨i,x⟩)
    · change 1 ≤ (G k).degree (core k a)
      rw [deg_core]
      split <;> omega
    · change 1 ≤ (G k).degree (copy i x)
      rw [deg_copy]
      split_ifs <;> omega

def Ad (k : ℕ) : Finset (V k) := univ.filter fun v => (G k).degree v = (G k).minDegree

def A2 (k : ℕ) : Finset (V k) := univ.filter fun v => (G k).degree v = 2

def N (S : Finset (V k)) : Finset (V k) := univ.filter fun v => ∃ u ∈ S, (G k).Adj u v

def X (k : ℕ) : Finset (V k) :=
  univ.filter fun v => ((G k).neighborFinset v ∩ N (Ad k)).card = 1

theorem ad_eq (hk : 2 ≤ k) : Ad k = leaves k := by
  ext v
  simp only [Ad, mem_filter, mem_univ, true_and, minimum]
  rcases v with a|⟨i,x⟩
  · change (G k).degree (core k a) = 1 ↔ core k a ∈ leaves k
    rw [deg_core]
    fin_cases a <;> simp [leaves, core] <;> omega
  · change (G k).degree (copy i x) = 1 ↔ copy i x ∈ leaves k
    rw [deg_copy]
    simp [leaves, core, copy_apply]
    split_ifs <;> omega

theorem nad_eq (hk : 2 ≤ k) : N (Ad k) = hubs k := by
  rw [ad_eq hk]
  ext v
  simp only [N, leaves, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  rcases v with a|⟨i,x⟩
  · simp [G, rel, hubs, core, mate]
  · simp [G, rel, hubs, core]

theorem x_eq (hk : 2 ≤ k) : X k = leaves k := by
  ext v
  simp only [X, mem_filter, mem_univ, true_and, nad_eq hk]
  rcases v with a|⟨i,x⟩
  · change ((G k).neighborFinset (core k a) ∩ hubs k).card = 1 ↔ core k a ∈ leaves k
    rw [nh_core]
    have h : Disjoint (univ.map (ports k)) (hubs k) := by simp [hubs, core, ports]
    have he := disjoint_iff_inter_eq_empty.mp h
    unfold hubs core at he
    fin_cases a <;> simp [hubs, leaves, mate, core, he]
  · change ((G k).neighborFinset (copy i x) ∩ hubs k).card = 1 ↔ copy i x ∈ leaves k
    rw [nh_copy, union_inter_distrib_right]
    have h : Disjoint ((internalN x).map (copy i)) (hubs k) := by simp [hubs, core, copy]
    rw [disjoint_iff_inter_eq_empty.mp h, empty_union]
    by_cases h0 : x = 0 <;> simp [h0, card_hubs, leaves, core, copy_apply]

theorem a2_mem (hk : 2 ≤ k) {v : V k} (hv : v ∈ A2 k) :
    ∃ (i : Fin k) (x : Fin 9), v = copy i x ∧ (x = 4 ∨ x = 5) := by
  have hd := (mem_filter.mp hv).2
  rcases v with a|⟨i,x⟩
  · change (G k).degree (core k a) = 2 at hd
    rw [deg_core] at hd
    split at hd <;> omega
  · change (G k).degree (copy i x) = 2 at hd
    rw [deg_copy] at hd
    refine ⟨i, x, rfl, ?_⟩
    split_ifs at hd <;> first | assumption | contradiction

theorem na2_mem (hk : 2 ≤ k) {v : V k} (hv : v ∈ N (A2 k)) :
    ∃ (i : Fin k) (x : Fin 9), v = copy i x ∧ x ∈ ({0, 1, 7} : Finset (Fin 9)) := by
  obtain ⟨w, hw, e⟩ := (mem_filter.mp hv).2
  obtain ⟨i, x, rfl, hx⟩ := a2_mem hk hw
  rw [← mem_neighborFinset, nh_copy, if_neg (show x ≠ 0 by rcases hx with rfl | rfl <;> decide),
    union_empty, mem_map] at e
  obtain ⟨y, hy, rfl⟩ := e
  exact ⟨i, y, rfl, (show ∀ x y : Fin 9, x = 4 ∨ x = 5 → y ∈ internalN x →
    y ∈ ({0, 1, 7} : Finset (Fin 9)) by decide) x y hx hy⟩

theorem independent (hk : 2 ≤ k) {u v : V k}
    (hu : u ∈ N (A2 k)) (hv : v ∈ N (A2 k)) : ¬(G k).Adj u v := by
  obtain ⟨i, x, rfl, hx⟩ := na2_mem hk hu
  obtain ⟨j, y, rfl, hy⟩ := na2_mem hk hv
  exact fun h => (show ∀ x y : Fin 9, x ∈ ({0, 1, 7} : Finset (Fin 9)) →
    y ∈ ({0, 1, 7} : Finset (Fin 9)) → y ∉ internalN x by decide) x y hx hy h.2

theorem local_five : ∀ D : Finset (Fin 9),
    (∀ x, x ≠ 0 → x ∉ D → 2 ≤ (D.filter fun y => y ∈ internalN x).card) → 5 ≤ D.card := by
  decide +kernel

#print axioms local_five

def part (D : Finset (V k)) (i : Fin k) : Finset (Fin 9) :=
  univ.filter fun x => copy i x ∈ D

theorem part_mem {D : Finset (V k)} {i : Fin k} {x : Fin 9} :
    x ∈ part D i ↔ copy i x ∈ D := by simp [part]

theorem inside (D : Finset (V k)) (i : Fin k) (x : Fin 9) (hx : x ≠ 0) :
    D.filter ((G k).Adj (copy i x)) =
    ((part D i).filter fun y => y ∈ internalN x).map (copy i) := by
  ext v
  rw [mem_filter, ← mem_neighborFinset, nh_copy, if_neg hx, union_empty, mem_map, mem_map]
  constructor
  · rintro ⟨hd, y, hy, rfl⟩
    exact ⟨y, mem_filter.mpr ⟨part_mem.mpr hd, hy⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨part_mem.mp (mem_filter.mp hy).1, y, (mem_filter.mp hy).2, rfl⟩

theorem at_least_five {D : Finset (V k)} (hd : (G k).IsKDominating 2 D) (i : Fin k) :
    5 ≤ (part D i).card := by
  apply local_five
  intro x hx hn
  have h := hd (copy i x) (fun h => hn (part_mem.mpr h))
  rwa [inside D i x hx, card_map] at h

theorem leaf_forced {D : Finset (V k)} (hd : (G k).IsKDominating 2 D) {v : V k}
    (hv : (G k).degree v = 1) : v ∈ D := by
  by_contra h
  have hle : (D.filter ((G k).Adj v)).card ≤ ((G k).neighborFinset v).card := by
    apply card_le_card
    intro y hy
    rw [mem_neighborFinset]
    exact (mem_filter.mp hy).2
  rw [card_neighborFinset_eq_degree, hv] at hle
  exact (by decide : ¬(2 : ℕ) ≤ 1) ((hd v h).trans hle)

theorem domination_lb {D : Finset (V k)} (hd : (G k).IsKDominating 2 D) :
    k * 5 + 2 ≤ D.card := by
  let parts (i : Fin k) := (part D i).map (copy i)
  let B := univ.biUnion parts
  have hB : B ⊆ D := by
    intro v hv
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
    exact part_mem.mp hx
  have hL : leaves k ⊆ D := by
    intro v hv
    rcases (show v = core k 2 ∨ v = core k 3 by simpa [leaves] using hv) with rfl|rfl
    · exact leaf_forced hd (by rw [deg_core, if_neg (by decide)])
    · exact leaf_forced hd (by rw [deg_core, if_neg (by decide)])
  have hdisj : Disjoint B (leaves k) := by
    rw [Finset.disjoint_left]
    intro v hv hv'
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hv
    obtain ⟨x, _, rfl⟩ := mem_map.mp hi
    simp [leaves, core, copy_apply] at hv'
  have hparts : (↑(univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint parts := by
    intro i _ j _ ne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv hj
    obtain ⟨x, _, rfl⟩ := mem_map.mp hv
    exact ne (mem_copy.mp hj).1
  calc
    k * 5 + 2 = (∑ _i : Fin k, 5) + 2 := by simp
    _ ≤ (∑ i : Fin k, (parts i).card) + 2 := by
      apply Nat.add_le_add_right
      exact sum_le_sum fun i _ => by simpa only [parts, card_map] using at_least_five hd i
    _ = (B ∪ leaves k).card := by
      rw [card_union_of_disjoint hdisj, card_leaves]
      unfold B
      rw [card_biUnion hparts]
    _ ≤ D.card := card_le_card (union_subset hB hL)

theorem gamma_lb (k : ℕ) : k * 5 + 2 ≤ (G k).kDominationNumber 2 := by
  have hex : {n | ∃ D : Finset (V k), (G k).IsKDominating 2 D ∧ D.card = n}.Nonempty :=
    ⟨_, univ, by simp [IsKDominating], rfl⟩
  obtain ⟨D, hd, he⟩ := Nat.sInf_mem hex
  unfold kDominationNumber
  rw [← he]
  exact domination_lb hd

open scoped Classical

theorem matching_le {α : Type*} [Fintype α] [DecidableEq α] (J : SimpleGraph α)
    [DecidableRel J.Adj] (n : ℕ)
    (h : ∀ M : J.Subgraph, M.IsMatching → M.edgeSet.toFinset.card ≤ n) :
    J.matchingNumber ≤ (n : ℝ) := by
  unfold matchingNumber
  apply csSup_le
  · exact ⟨_, (⊥ : J.Subgraph), fun _ hv => by simp at hv, rfl⟩
  · rintro _ ⟨M, hM, rfl⟩
    exact Nat.cast_le.mpr (h M hM)

theorem no_matching (hk : 2 ≤ k) :
    ((G k).induce (↑(N (A2 k)) : Set (V k))).matchingNumber ≤ 0 := by
  let J := (G k).induce (↑(N (A2 k)) : Set (V k))
  rw [← Nat.cast_zero (R := ℝ)]
  apply matching_le J 0
  intro M _
  have h : M.edgeSet.toFinset = ∅ := by
    apply eq_empty_of_forall_notMem
    intro e he
    rw [Set.mem_toFinset] at he
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [Subgraph.mem_edgeSet] at he
      exact independent hk x.property y.property (M.adj_sub he)
  rw [h]
  exact le_rfl


theorem one_star {α : Type*} [Fintype α] [DecidableEq α] {J : SimpleGraph α}
    {M : J.Subgraph} (hm : M.IsMatching) (v : α) :
    (M.edgeSet.toFinset.filter fun e => v ∈ e).card ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨he, hev⟩ := mem_filter.mp he
  obtain ⟨hf, hfv⟩ := mem_filter.mp hf
  rw [Set.mem_toFinset] at he hf
  obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hev
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hfv
  rw [Subgraph.mem_edgeSet] at he hf
  rw [hm.eq_of_adj_left he hf]

theorem piece_bound {α : Type*} [Fintype α] [DecidableEq α] {J : SimpleGraph α}
    {M : J.Subgraph} (hm : M.IsMatching) (U : Finset α) :
    2 * (M.edgeSet.toFinset.filter fun e => e.toFinset ⊆ U).card ≤ U.card := by
  let P := M.edgeSet.toFinset.filter fun e => e.toFinset ⊆ U
  have hes {e : Sym2 α} (he : e ∈ P) : e ∈ M.edgeSet :=
    Set.mem_toFinset.mp (mem_filter.mp he).1
  have hd : (↑P : Set (Sym2 α)).PairwiseDisjoint Sym2.toFinset := by
    intro e he f hf ne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hve hvf
    rw [Sym2.mem_toFinset] at hve hvf
    obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.mp hve
    obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.mp hvf
    have ha := hes he
    have hb := hes hf
    rw [Subgraph.mem_edgeSet] at ha hb
    exact ne (by rw [hm.eq_of_adj_left ha hb])
  have two : ∀ e ∈ P, e.toFinset.card = 2 := fun e he =>
    Sym2.card_toFinset_of_not_isDiag e (J.not_isDiag_of_mem_edgeSet (M.edgeSet_subset (hes he)))
  have hs : P.biUnion Sym2.toFinset ⊆ U := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp he).2 hxe
  calc
    2 * P.card = ∑ e ∈ P, e.toFinset.card := by
      rw [sum_congr rfl two, sum_const, smul_eq_mul, mul_comm]
    _ = (P.biUnion Sym2.toFinset).card := (card_biUnion hd).symm
    _ ≤ U.card := card_le_card hs

theorem edge_cases {u v : V k} (h : (G k).Adj u v) :
    core k 0 ∈ s(u, v) ∨ core k 1 ∈ s(u, v) ∨
    ∃ i : Fin k, s(u,v).toFinset ⊆ univ.map (copy i) := by
  rcases u with a|⟨i,x⟩ <;> rcases v with b|⟨j,y⟩
  · change b = mate a at h
    subst b
    fin_cases a <;> simp [core, mate]
  · have ha : a = 0 ∨ a = 1 := (show ∀ a : Fin 4, a.val < 2 → a = 0 ∨ a = 1 by decide) a h.1
    rcases ha with rfl|rfl <;> simp [core]
  · have hb : b = 0 ∨ b = 1 := (show ∀ b : Fin 4, b.val < 2 → b = 0 ∨ b = 1 by decide) b h.1
    rcases hb with rfl|rfl <;> simp [core]
  · have e : i = j := h.1
    subst j
    refine Or.inr (Or.inr ⟨i, ?_⟩)
    rw [Sym2.toFinset_mk_eq]
    exact insert_subset (mem_map.mpr ⟨x, mem_univ _, rfl⟩)
      (singleton_subset_iff.mpr (mem_map.mpr ⟨y, mem_univ _, rfl⟩))

theorem matching_ub (k : ℕ) : (G k).matchingNumber ≤ ((k * 4 + 2 : ℕ) : ℝ) := by
  apply matching_le
  intro M hm
  let E := M.edgeSet.toFinset
  let B (i : Fin k) := E.filter fun e => e.toFinset ⊆ univ.map (copy i)
  let S (a : Fin 4) := E.filter fun e => core k a ∈ e
  have hub (a : Fin 4) : (S a).card ≤ 1 := one_star hm _
  have localBound (i : Fin k) : (B i).card ≤ 4 := by
    have h : 2 * (B i).card ≤ (univ.map (copy i)).card := piece_bound hm _
    rw [card_map, card_univ, Fintype.card_fin] at h
    omega
  have cover : E ⊆ (univ.biUnion B) ∪ (S 0 ∪ S 1) := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ u v =>
      have h : s(u,v) ∈ M.edgeSet := Set.mem_toFinset.mp he
      rw [Subgraph.mem_edgeSet] at h
      rw [mem_union, mem_union]
      rcases edge_cases (M.adj_sub h) with h0|h1|⟨i, hi⟩
      · exact Or.inr (Or.inl (mem_filter.mpr ⟨he, h0⟩))
      · exact Or.inr (Or.inr (mem_filter.mpr ⟨he, h1⟩))
      · exact Or.inl (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨he, hi⟩⟩)
  have hb : (univ.biUnion B).card ≤ k * 4 := by
    calc
      _ ≤ ∑ i : Fin k, (B i).card := card_biUnion_le
      _ ≤ ∑ _i : Fin k, 4 := sum_le_sum fun i _ => localBound i
      _ = k * 4 := by simp
  have hs : (S 0 ∪ S 1).card ≤ 2 :=
    (card_union_le _ _).trans (Nat.add_le_add (hub 0) (hub 1))
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add hb hs))

#print axioms matching_ub

theorem matching_from {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (J : SimpleGraph α) [DecidableRel J.Adj] (L R : β → α)
    (hl : Function.Injective L) (hr : Function.Injective R)
    (hne : ∀ i j, L i ≠ R j) (he : ∀ i, J.Adj (L i) (R i)) :
    (Fintype.card β : ℝ) ≤ J.matchingNumber := by
  let M : J.Subgraph := {
    verts := Set.range L ∪ Set.range R
    Adj := fun x y => ∃ i, (x = L i ∧ y = R i) ∨ (x = R i ∧ y = L i)
    adj_sub := by
      rintro _ _ ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact he i
      · exact (he i).symm
    edge_vert := by
      rintro _ _ ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    symm := by
      constructor
      rintro _ _ ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
  }
  have hm : M.IsMatching := by
    rintro v (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨R i, ⟨i, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      rintro y ⟨j, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
      · exact congrArg R (hl h).symm
      · exact False.elim (hne _ _ h)
    · refine ⟨L i, ⟨i, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
      rintro y ⟨j, ⟨h, rfl⟩ | ⟨h, rfl⟩⟩
      · exact False.elim (hne _ _ h.symm)
      · exact congrArg L (hr h).symm
  have hc : Fintype.card β ≤ M.edgeSet.toFinset.card := by
    rw [← card_univ]
    apply card_le_card_of_injOn fun i => s(L i, R i)
    · intro i _
      change s(L i, R i) ∈ M.edgeSet.toFinset
      rw [Set.mem_toFinset, Subgraph.mem_edgeSet]
      exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
    · intro i _ j _ hij
      rcases Sym2.eq_iff.mp hij with ⟨h, _⟩ | ⟨h, _⟩
      · exact hl h
      · exact False.elim (hne _ _ h)
  apply le_trans (Nat.cast_le.mpr hc)
  unfold matchingNumber
  apply le_csSup
  case h₂ => exact ⟨M, hm, rfl⟩
  refine ⟨(Fintype.card α : ℝ), ?_⟩
  rintro _ ⟨M', hm', rfl⟩
  apply Nat.cast_le.mpr
  have h := matching_card_bound J M' hm'
  omega

def mL (x : Fin 4) : Fin 9 := ⟨x.val, by omega⟩

def mR (x : Fin 4) : Fin 9 :=
  match x.val with
  | 0 => 4
  | 1 => 5
  | 2 => 7
  | _ => 6

def hL (x : Fin 2) : Fin 4 := ⟨x.val, by omega⟩

def hR (x : Fin 2) : Fin 4 := mate (hL x)

abbrev Pairs (k : ℕ) := Fin 2 ⊕ (Fin k × Fin 4)

def leftEnd : Pairs k → V k
  | Sum.inl x => core k (hL x)
  | Sum.inr p => copy p.1 (mL p.2)

def rightEnd : Pairs k → V k
  | Sum.inl x => core k (hR x)
  | Sum.inr p => copy p.1 (mR p.2)

theorem matching_lb (k : ℕ) : ((k * 4 + 2 : ℕ) : ℝ) ≤ (G k).matchingNumber := by
  have h : k * 4 + 2 = Fintype.card (Pairs k) := by simp [Pairs, add_comm]
  rw [h]
  apply matching_from (G k) leftEnd rightEnd
  · rintro (x|⟨i,x⟩) (y|⟨j,y⟩) e
    · exact congrArg Sum.inl ((show ∀ x y, hL x = hL y → x = y by decide) x y (Sum.inl.inj e))
    · contradiction
    · contradiction
    · obtain ⟨rfl, eq⟩ := Prod.mk.inj (Sum.inr.inj e)
      exact congrArg (fun x => Sum.inr (i, x)) ((show ∀ x y, mL x = mL y → x = y by decide) x y eq)
  · rintro (x|⟨i,x⟩) (y|⟨j,y⟩) e
    · exact congrArg Sum.inl ((show ∀ x y, hR x = hR y → x = y by decide) x y (Sum.inl.inj e))
    · contradiction
    · contradiction
    · obtain ⟨rfl, eq⟩ := Prod.mk.inj (Sum.inr.inj e)
      exact congrArg (fun x => Sum.inr (i, x)) ((show ∀ x y, mR x = mR y → x = y by decide) x y eq)
  · rintro (x|⟨i,x⟩) (y|⟨j,y⟩) e
    · exact (show ∀ x y, hL x ≠ hR y by decide) x y (Sum.inl.inj e)
    · contradiction
    · contradiction
    · exact (show ∀ x y, mL x ≠ mR y by decide) x y (Prod.mk.inj (Sum.inr.inj e)).2
  · rintro (x|⟨i,x⟩)
    · exact rfl
    · exact ⟨rfl, (show ∀ x, mR x ∈ internalN (mL x) by decide) x⟩

#print axioms matching_lb

def choice9 : Finset (Fin 9) := {0, 1, 2, 3, 4}

def witness (k : ℕ) : Finset (V k) :=
  (univ.biUnion fun i : Fin k => choice9.map (copy i)) ∪ leaves k

theorem witness_mem (i : Fin k) (x : Fin 9) : copy i x ∈ witness k ↔ x ∈ choice9 := by
  simp only [witness, mem_union, mem_biUnion, mem_univ, true_and, mem_copy]
  simp [leaves, core, copy_apply]

theorem witness_core (a : Fin 4) (h : core k a ∉ witness k) : a.val < 2 := by
  have h' : core k a ∉ leaves k := fun ha => h (mem_union.mpr (Or.inr ha))
  fin_cases a <;> simp [leaves, core] at h' ⊢

theorem witness_dominates (hk : 2 ≤ k) : (G k).IsKDominating 2 (witness k) := by
  rintro (a|⟨i,x⟩) hn
  · have ha := witness_core a hn
    have h : univ.map (ports k) ⊆ (witness k).filter ((G k).Adj (core k a)) := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := mem_map.mp hv
      exact mem_filter.mpr ⟨(witness_mem j 0).mpr (by decide), ha, rfl⟩
    have hh := card_le_card h
    rw [card_map, card_univ, Fintype.card_fin] at hh
    exact hk.trans hh
  · have hx : x ∉ choice9 := fun h => hn ((witness_mem i x).mpr h)
    have hx0 : x ≠ 0 := by rintro rfl; exact hx (by decide)
    have he : part (witness k) i = choice9 := by
      ext y
      rw [part_mem, witness_mem]
    change 2 ≤ ((witness k).filter ((G k).Adj (copy i x))).card
    rw [inside _ _ _ hx0, card_map, he]
    exact (show ∀ x : Fin 9, x ∉ choice9 → 2 ≤ (choice9.filter fun y => y ∈ internalN x).card
      by decide) x hx

theorem gamma_eq (hk : 2 ≤ k) : (G k).kDominationNumber 2 = k * 5 + 2 := by
  apply le_antisymm _ (gamma_lb k)
  apply le_trans ((G k).kDominationNumber_le_of_isKDominating (witness_dominates hk))
  have h : (univ.biUnion fun i : Fin k => choice9.map (copy i)).card ≤ k * 5 := by
    apply card_biUnion_le.trans
    simp [show choice9.card = 5 by decide]
  exact (card_union_le _ _).trans (Nat.add_le_add h (card_leaves k).le)

#print axioms gamma_eq

theorem corrected_matching_eq (hk : 2 ≤ k) :
    ((G k).induce (↑(N (A2 k)) : Set (V k))).matchingNumber = 0 := by
  apply le_antisymm (no_matching hk)
  let J := (G k).induce (↑(N (A2 k)) : Set (V k))
  have h : (Fintype.card Empty : ℝ) ≤ J.matchingNumber :=
    matching_from J (fun x : Empty => x.elim) (fun x : Empty => x.elim)
      (fun x => x.elim) (fun x => x.elim) (fun x => x.elim) (fun x => x.elim)
  simpa using h

theorem parameters (hk : 2 ≤ k) :
    (G k).Connected ∧ 2 < Fintype.card (V k) ∧ (G k).minDegree = 1 ∧
    (G k).kDominationNumber 2 = k * 5 + 2 ∧
    (G k).matchingNumber = ((k * 4 + 2 : ℕ) : ℝ) ∧
    ((G k).induce (↑(N (A2 k)) : Set (V k))).matchingNumber = 0 ∧ (X k).card = 2 :=
  ⟨connected (by omega), by rw [order]; omega, minimum k, gamma_eq hk,
    le_antisymm (matching_ub k) (matching_lb k), corrected_matching_eq hk,
    by rw [x_eq hk, card_leaves]⟩

theorem exact_gap (hk : 2 ≤ k) :
    ((G k).kDominationNumber 2 : ℝ) -
      ((G k).matchingNumber + ((G k).induce (↑(N (A2 k)) : Set (V k))).matchingNumber +
        (X k).card) = (k : ℝ) - 2 := by
  obtain ⟨_, _, _, hd, hm, hr, hx⟩ := parameters hk
  rw [hd, hm, hr, hx]
  push_cast
  linarith

theorem failure (hk : 3 ≤ k) :
    ¬ ((G k).kDominationNumber 2 : ℝ) ≤
      (G k).matchingNumber + ((G k).induce (↑(N (A2 k)) : Set (V k))).matchingNumber +
        (X k).card := by
  have h : (2 : ℝ) < k := by exact_mod_cast (show 2 < k by omega)
  exact not_le.mpr (sub_pos.mp ((exact_gap (by omega : 2 ≤ k)).symm ▸ sub_pos.mpr h))

theorem thirty_one : Fintype.card (V 3) = 31 ∧ (G 3).Connected ∧
    (G 3).kDominationNumber 2 = 17 ∧ (G 3).matchingNumber = 14 ∧
    ((G 3).induce (↑(N (A2 3)) : Set (V 3))).matchingNumber = 0 ∧ (X 3).card = 2 := by
  obtain ⟨hc, _, _, hd, hm, hr, hx⟩ := parameters (k := 3) (by decide)
  exact ⟨order 3, hc, hd, by rw [hm]; norm_num, hr, hx⟩

#print axioms parameters
#print axioms exact_gap
#print axioms thirty_one

theorem not_conjecture392f :
    ¬ (∀ {α : Type} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
      let A2 := Finset.univ.filter fun v => G.degree v = 2
      let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
      let X := Finset.univ.filter fun v => (G.neighborFinset v ∩ N Ad).card = 1
      (G.kDominationNumber 2 : ℝ) ≤
        G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + X.card) := by
  intro h
  exact failure (k := 3) (by decide) (h (G 3) (connected (by decide)) (by rw [order]; decide))

#print axioms gamma_lb
#print axioms no_matching
#print axioms failure
#print axioms not_conjecture392f


end Root392

