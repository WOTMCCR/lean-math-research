module
public import StemPair
public import HostTree

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj] {U A W P : Finset V} {D : Multiset ℕ}

lemma plant (hj : Joined G U) (ha : A ⊆ U) (hr : U.card+2*A.card ≤ Fintype.card V) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj) (W P : Finset V),
      Stems G U A H W P := by
  induction A using Finset.induction_on with
  | empty => exact ⟨G,inferInstance,U,∅,Stems.initial hj⟩
  | @insert x S hn ih =>
    rw [card_insert_of_notMem hn] at hr
    obtain ⟨hx,hs⟩ := insert_subset_iff.mp ha
    obtain ⟨H,dec,W,P,h⟩ := ih hs (by omega)
    have hw := h.whole
    obtain ⟨a,h₁⟩ := size_of_room (U:=W) (by omega)
    obtain ⟨b,h₂⟩ := size_of_room (U:=insert a W) (by rw [card_insert_of_notMem h₁];omega)
    exact ⟨_,_,_,_,h.extend hx hn h₁ h₂⟩

omit [Fintype V] in
lemma Stems.marked (h : Stems G U U H W P) (hj : Joined G U) (hn : 1 < U.card) :
    LeafCode H W P := by
  have hp : P ⊆ W := by rw [h.parts];exact subset_union_right
  refine ⟨hp,?_,?_,fun _ hv => (h.stem _ hv).2⟩
  · intro x hx
    rw [h.parts] at hx
    rcases mem_union.mp hx with hx|hx
    · exact (h.touch _ hx).trans (ite_eq_left hx)
    · exact (h.stem _ hx).1
  · intro x hx hl
    rw [h.parts] at hx
    rcases mem_union.mp hx with hx|hx
    · change inside H W x = 1 at hl
      rw [h.host x hx,ite_eq_left hx] at hl
      have := inside_pos (joined_adj hj hn hx)
      omega
    · exact hx

omit [Fintype V] [DecidableEq V] in
lemma degree_map_count (U : Finset V) (f : V → ℕ) (i : ℕ) :
    (U.val.map f).count i = ∑ x ∈ U, unitAt i (f x) := by
  rw [Multiset.count_map,← filter_val,card_val]
  simp [unitAt,eq_comm]

/-- An induced graph with the specified degrees, private leaf supports and
a lower bound which can be extended without recomputing an optimizer. -/
structure Blossom (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (D : Multiset ℕ) (l r d : ℕ) : Prop where
  joined : Joined G U
  size : U.card = 3*l+7*r+4*d
  profile : ∀ i, tally G U i = (D + fronds l r d).count i
  tips : normalTips G U
  cost : ∀ E, AllSeen G U E → 2*l+4*r+2*d ≤ E.card

lemma blossom_base (hroom : 3*D.card ≤ Fintype.card V) (hn : 2 ≤ D.card)
    (hp : ∀ k ∈ D, 2 ≤ k) (hs : D.sum+2 = 3*D.card) :
    ∃ (H : SimpleGraph V) (_ : DecidableRel H.Adj) (W : Finset V),
      Blossom H W D D.card 0 0 := by
  obtain ⟨he,hm,hpos⟩ := lower_simple hp
  let B := D.map (·-1)
  have hb : B.card = D.card := Multiset.card_map _ _
  obtain ⟨G,hdec,U,hj,hc,ht⟩ := tree_on_room (D:=B) (V:=V)
    (by omega) (by omega) (fun _ => hpos) (by dsimp [B] at *;omega)
  obtain ⟨H,dec,W,P,h⟩ := plant hj (Subset.refl U) (by omega)
  have hw := h.whole
  have hsize := h.size
  have hcode := h.marked hj (by omega)
  refine ⟨H,dec,W,h.connected,by omega,?_,normal_of_code h.connected (by omega) hcode,?_⟩
  · intro i
    have hbag : U.val.map (inside G U) = B := by
      rw [Multiset.ext]
      intro k
      rw [degree_map_count]
      exact ht k
    have hg : U.val.map (fun x => inside G U x + 1) = D := by
      have hh := congrArg (Multiset.map (fun n : ℕ => n+1)) hbag
      rw [Multiset.map_map] at hh
      exact hh.trans hm
    have hU : (∑ x ∈ U, unitAt i (inside H W x)) = D.count i := by
      rw [← hg,degree_map_count]
      refine sum_congr rfl ?_
      intro x hx
      rw [h.host x hx,ite_eq_left hx]
    have hs' : (∑ x ∈ W, unitAt i (inside H W x)) =
        (∑ x ∈ U, unitAt i (inside H W x)) + ∑ x ∈ P, unitAt i (inside H W x) := by
      exact (congrArg (fun T => ∑ x ∈ T, unitAt i (inside H W x)) h.parts).trans
        (sum_union h.away)
    rw [tally,hs',hU,h.counts,Multiset.count_add,count_buds,hc,hb]
    ring
  · intro E hE
    have := code_lower hcode hE
    omega

end Equality
