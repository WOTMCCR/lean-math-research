module
public import Cutoff

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma degree_multiset_bound (s : Multiset ℕ) (h : ∀ d ∈ s, 0 < d) :
    2*s.card ≤ s.sum + s.count 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons d s ih =>
    have hd := h d (by simp)
    have hi := ih (fun x hx => h x (by simp [hx]))
    rw [Multiset.card_cons,Multiset.sum_cons,Multiset.count_cons]
    split <;> omega

omit [DecidableEq V] in
lemma annihilation_edge_bound (hG : G.Connected) (hn : 1 < Fintype.card V) :
    2 * G.annihilationNumber ≤ G.edgeFinset.card + (leaves G).card := by
  have hcount : (degreeMultiset G).count 1 = (leaves G).card := by
    unfold degreeMultiset leaves
    rw [Multiset.count_map,← Finset.filter_val,Finset.card_val]
    congr 1; ext v; simp [eq_comm]
  have ha : G.annihilationNumber ≤ (G.edgeFinset.card + (leaves G).card) / 2 := by
    apply Finset.sup_le
    intro s hs
    obtain ⟨hm,hb⟩ := mem_filter.mp hs
    have hsub := Finset.mem_Iic.mp hm
    have hc := Multiset.count_le_of_le 1 hsub
    have hp (d : ℕ) (hd : d ∈ s) : 0 < d := by
      obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hsub hd)
      exact positive hG hn v
    have := degree_multiset_bound s hp
    omega
  omega

theorem sharp_iff (hG : G.Connected) (hn : 2 < Fintype.card V) :
    G.totalDominationNumber = G.annihilationNumber + 1 ↔
    G.edgeFinset.card + (leaves G).card < 2 * G.totalDominationNumber := by
  constructor
  · intro h
    by_contra! hle
    have := annihilation_from_boundary hG hn 0 hle
    omega
  · intro h
    have ha := annihilation_edge_bound hG (by omega)
    have := plus_one hG hn
    omega

omit [DecidableEq V] in
lemma dom_minimum (hG : G.Connected) (hn : 1 < Fintype.card V) :
    ∃ D : Finset V, (∀ v, ∃ w ∈ D, G.Adj v w) ∧ D.card = G.totalDominationNumber := by
  let T := {n | ∃ D : Finset V, G.IsTotalNDominatingSet n D}
  have hnT : T.Nonempty := by
    refine ⟨univ.card,univ,⟨?_,rfl⟩⟩
    intro v
    obtain ⟨w,hw⟩ := (G.degree_pos_iff_exists_adj v).mp (positive hG hn v)
    exact ⟨w,mem_univ _,hw⟩
  obtain ⟨D,hD⟩ := Nat.sInf_mem hnT
  exact ⟨D,hD.isTotalDominating,hD.card_eq⟩

lemma triangle_edge_seed (hG : G.Connected) (hn : 2 < Fintype.card V)
    {a b c w : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a)
    (aw : G.Adj a w) (hwb : w ≠ b) (hwc : w ≠ c) :
    G.totalDominationNumber ≤ G.annihilationNumber := by
  let S : Finset V := {a,b,c}
  let A : Finset V := {b,c}
  let B : Finset V := {a}
  apply annihilation_from_boundary hG hn 0
  apply finish_state (S:=S) (c:=0) hG ⟨a,by simp [S]⟩
  refine ⟨A,B,?_,?_,?_,.inr ⟨w,?_,?_,?_⟩⟩
  · ext x; simp [S,A,B,or_comm,or_left_comm]
  · have h₁ : 1 ≤ inside G {c} b :=
      card_pos.mpr ⟨c,mem_filter.mpr ⟨mem_singleton_self _,bc⟩⟩
    have h₂ : 2 ≤ inside G A a :=
      one_lt_card.mpr ⟨b,mem_filter.mpr ⟨by simp [A],ab⟩,
        c,mem_filter.mpr ⟨by simp [A],ca.symm⟩,bc.ne⟩
    have h₃ : arcs G A = arcs G {c} + 2*inside G {c} b :=
      arcs_insert G (by simp [bc.ne])
    have h₄ : arcs G S = arcs G A + 2*inside G A a :=
      arcs_insert G (by simp [ab.ne,ca.ne.symm])
    have hA : A.card = 2 := card_pair bc.ne
    have hB : B.card = 1 := card_singleton _
    omega
  · intro x hx
    simp only [S,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨b,by simp [A],ab⟩
    · exact ⟨c,by simp [A],bc⟩
    · exact ⟨b,by simp [A],bc.symm⟩
  · simp [S,aw.ne.symm,hwb,hwc]
  · exact ⟨a,by simp [S],aw.symm⟩
  · intro x hx
    simp only [S,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨w,by simp,aw⟩
    · exact ⟨a,by simp [B],ab.symm⟩
    · exact ⟨a,by simp [B],ca⟩

theorem triangle_bound (hG : G.Connected) (hn : 3 < Fintype.card V)
    {a b c : V} (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) :
    G.totalDominationNumber ≤ G.annihilationNumber := by
  let S : Finset V := {a,b,c}
  have hs : S.card = 3 := by simp [S,ab.ne,bc.ne,ca.ne.symm]
  obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset V).card by simpa [hs] using hn)
  obtain ⟨x,hx,w,hw,hxw⟩ := crossing hG
    (show S.Nonempty from ⟨a,by simp [S]⟩) ⟨v,hv⟩
  simp only [S,mem_insert,mem_singleton] at hx hw
  push Not at hw
  rcases hx with rfl|rfl|rfl
  · exact triangle_edge_seed hG (by omega) ab bc ca hxw hw.2.1 hw.2.2
  · exact triangle_edge_seed hG (by omega) bc ca ab hxw hw.2.2 hw.1
  · exact triangle_edge_seed hG (by omega) ca ab bc hxw hw.1 hw.2.1

theorem block_bound (hG : G.Connected) (hn : 3 < Fintype.card V)
    (hi : ∀ u (p : G.Walk u u), p.IsCycle →
      ∀ x ∈ p.support, ∀ y ∈ p.support, x ≠ y → G.Adj x y)
    (hc : ∃ u, ∃ p : G.Walk u u, p.IsCycle) :
    G.totalDominationNumber ≤ G.annihilationNumber := by
  obtain ⟨u,p,hp⟩ := hc
  have hlen := hp.three_le_length
  have hpne (i j : ℕ) (hi : 1 ≤ i) (hj : 1 ≤ j)
      (hi' : i ≤ 3) (hj' : j ≤ 3) (hne : i ≠ j) : p.getVert i ≠ p.getVert j := by
    intro h
    exact hne (hp.getVert_injOn ⟨hi,by omega⟩ ⟨hj,by omega⟩ h)
  have h₁ := hi u p hp _ (p.getVert_mem_support 1) _ (p.getVert_mem_support 2)
    (hpne 1 2 (by decide) (by decide) (by decide) (by decide) (by decide))
  have h₂ := hi u p hp _ (p.getVert_mem_support 2) _ (p.getVert_mem_support 3)
    (hpne 2 3 (by decide) (by decide) (by decide) (by decide) (by decide))
  have h₃ := hi u p hp _ (p.getVert_mem_support 3) _ (p.getVert_mem_support 1)
    (hpne 3 1 (by decide) (by decide) (by decide) (by decide) (by decide))
  exact triangle_bound hG hn h₁ h₂ h₃

end Equality
