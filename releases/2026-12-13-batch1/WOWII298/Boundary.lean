module
public import Frontiers

@[expose] public section

namespace Total
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma finish_state (hG : G.Connected) {S : Finset V} {c : ℕ}
    (hne : S.Nonempty) (ht : State G c S) :
    2*G.totalDominationNumber ≤ G.edgeFinset.card + (leaves G).card + c := by
  classical
  let F := (univ : Finset V).powerset.filter (fun U => U.Nonempty ∧ State G c U)
  have hf (U : Finset V) : U ∈ F ↔ U.Nonempty ∧ State G c U := by simp [F]
  obtain ⟨U,hu,hmax⟩ := exists_max_image F Finset.card ⟨S,(hf S).mpr ⟨hne,ht⟩⟩
  obtain ⟨hne',ht'⟩ := (hf U).mp hu
  have hall : U = univ := by
    apply eq_univ_of_forall
    intro v
    by_contra hv
    obtain ⟨w,hw,hgrow⟩ := grow hG hne' ht' ⟨v,hv⟩
    have hle := hmax (insert w U) ((hf _).mpr ⟨insert_nonempty _ _,hgrow⟩)
    rw [card_insert_of_notMem hw] at hle
    omega
  rw [hall] at ht'
  obtain ⟨A,B,_,hc,ha,hb⟩ := ht'
  rw [arcs_univ] at hc
  change 2*(A.card+B.card) ≤ 2*G.edgeFinset.card + 2*((leaves G).card+c) at hc
  have h₁ := domination_le (G:=G) (D:=A) (fun v => ha v (mem_univ _))
  rcases hb with hb | ⟨v,hv,_⟩
  · have h₂ := domination_le (G:=G) (D:=B) (fun v => hb v (mem_univ _))
    omega
  · exact (hv (mem_univ _)).elim

theorem general_boundary (hG : G.Connected) (hn : 2 < Fintype.card V) :
    2*G.totalDominationNumber ≤ G.edgeFinset.card + (leaves G).card + 2 := by
  obtain ⟨v,hv⟩ := high_vertex hG hn
  rw [← G.card_neighborFinset_eq_degree] at hv
  obtain ⟨u,hu,z,hz,huz⟩ := one_lt_card.mp hv
  have huv := (G.mem_neighborFinset v u).mp hu
  have hzv := (G.mem_neighborFinset v z).mp hz
  let A : Finset V := {u,v}
  let B : Finset V := {v}
  apply finish_state hG (show A.Nonempty from ⟨v,by simp [A]⟩)
  refine ⟨A,B,?_,?_,?_,.inr ⟨z,?_,?_,?_⟩⟩
  · exact union_eq_left.mpr (by simp [A,B])
  · have hinside : 0 < inside G {v} u :=
      card_pos.mpr ⟨v,mem_filter.mpr ⟨mem_singleton_self _,huv.symm⟩⟩
    have h₁ : arcs G A = arcs G {v} + 2*inside G {v} u :=
      arcs_insert G (by simp [huv.ne.symm])
    have h₂ : A.card = 2 := card_pair huv.ne.symm
    have h₃ : B.card = 1 := card_singleton _
    omega
  · intro x hx
    simp only [A,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨v,by simp [A],huv.symm⟩
    · exact ⟨u,by simp [A],huv⟩
  · simp [A,huz.symm,hzv.ne.symm]
  · exact ⟨v,by simp [A],hzv.symm⟩
  · intro x hx
    simp only [A,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨v,by simp [B],huv.symm⟩
    · exact ⟨z,mem_insert_self _ _,hzv⟩

lemma disjoint_seed {A B : Finset V} (hG : G.Connected) (hne : (A ∪ B).Nonempty)
    (hdis : Disjoint A B) (ha : Covers G A (A ∪ B)) (hb : Covers G B (A ∪ B)) :
    2*G.totalDominationNumber ≤ G.edgeFinset.card + (leaves G).card := by
  have hcount (v : V) (hv : v ∈ A ∪ B) : 2 ≤ inside G (A ∪ B) v := by
    obtain ⟨x,hx,hvx⟩ := ha v hv
    obtain ⟨y,hy,hvy⟩ := hb v hv
    have hxy : x ≠ y := fun h => disjoint_left.mp hdis hx (h.symm ▸ hy)
    exact one_lt_card.mpr ⟨x,mem_filter.mpr ⟨mem_union_left _ hx,hvx⟩,
      y,mem_filter.mpr ⟨mem_union_right _ hy,hvy⟩,hxy⟩
  have hs : (A ∪ B).card * 2 ≤ arcs G (A ∪ B) := by
    simpa [arcs] using (sum_le_sum hcount : (∑ _v ∈ A ∪ B, (2 : ℕ)) ≤ arcs G (A ∪ B))
  rw [card_union_of_disjoint hdis] at hs
  exact finish_state (c:=0) hG hne ⟨A,B,rfl,by omega,ha,.inl hb⟩

theorem square_boundary (hG : G.Connected) {a b c d : V}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a) :
    2*G.totalDominationNumber ≤ G.edgeFinset.card + (leaves G).card := by
  let A : Finset V := {a,b}
  let B : Finset V := {c,d}
  apply disjoint_seed (A:=A) (B:=B) hG (by exact ⟨a,by simp [A]⟩)
  · simp [A,B,hac.symm,had.symm,hbc.symm,hbd.symm]
  · intro v hv
    simp only [A,B,mem_union,mem_insert,mem_singleton] at hv
    rcases hv with ((rfl | rfl) | (rfl | rfl))
    · exact ⟨b,by simp [A],ab⟩
    · exact ⟨a,by simp [A],ab.symm⟩
    · exact ⟨b,by simp [A],bc.symm⟩
    · exact ⟨a,by simp [A],da⟩
  · intro v hv
    simp only [A,B,mem_union,mem_insert,mem_singleton] at hv
    rcases hv with ((rfl | rfl) | (rfl | rfl))
    · exact ⟨d,by simp [B],da.symm⟩
    · exact ⟨c,by simp [B],bc⟩
    · exact ⟨d,by simp [B],cd⟩
    · exact ⟨c,by simp [B],cd.symm⟩

end Total
