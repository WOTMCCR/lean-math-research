module
public import GapLedger

@[expose] public section
namespace Gap
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable {S O B T : Finset V} {d : ℕ} {x : V}


omit [Fintype V] in
lemma outside_same (hx : x ∉ S) :
    insert x S \ insert x O = S \ O := by
  ext v
  simp only [mem_sdiff,mem_insert]
  by_cases hv : v = x
  · simp [hv,hx]
  · simp [hv]

lemma Ledger.omit_vertex (h : Ledger G d S O B T) (hx : x ∉ S)
    (hy : ∃ y ∉ S, G.Adj x y) (ht : inside G T x = 0)
    (hb : 0 < inside G B x) :
    Ready G d (insert x S) := by
  let T' := if inside G B x = 1 then insert x T else T
  have ho : x ∉ O := fun hm => hx (h.sub hm)
  have hz : x ∉ T := fun hm => ho (h.temp hm)
  have he : insert x S \ insert x O = S \ O := outside_same hx
  have hs : T ⊆ T' := by
    unfold T'
    split
    · exact subset_insert _ _
    · exact Subset.rfl
  refine ⟨insert x O,rest G x B,T',insert_subset_insert _ h.sub,?_,?_,?_,?_,?_⟩
  · rw [he]
    exact fun _ hv => h.bank (mem_filter.mp hv).1
  · unfold T'
    split
    · exact insert_subset_insert _ h.temp
    · exact fun _ hv => mem_insert_of_mem (h.temp hv)
  · intro v hv
    rcases mem_union.mp hv with hv|hv
    · exact h.remains (mem_union_left _ (mem_filter.mp hv).1) (mem_filter.mp hv).2
    by_cases h₁ : v = x
    · obtain ⟨y,hy,a⟩ := hy
      exact ⟨y,by simp [hy,a.ne.symm],by rw [h₁];exact a⟩
    have hv' : v ∈ T := by
      unfold T' at hv
      split at hv
      · exact (mem_insert.mp hv).resolve_left h₁
      · exact hv
    exact h.remains (mem_union_right _ hv') (inside_zero ht hv')
  · rw [he]
    intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · have hl := inside_mono (G:=G) h.bank v
      unfold T'
      by_cases h1 : inside G B v = 1
      · simp only [h1,ite_true,mem_insert_self]
        omega
      · split_ifs; omega
    have hc := h.cover v hv
    by_cases ht' : v ∈ T
    · simp only [ht',hs ht',ite_true] at hc ⊢
      exact hc
    · simp only [ht',ite_false] at hc
      omega
  · rw [card_insert_of_notMem hx,card_insert_of_notMem ho,excess_insert G d hx,Nat.mul_add,Nat.mul_one]
    have h0 := h.cost
    have hc := h.count hy
    have hr := rest_card G x B
    unfold T'
    split
    · rw [card_insert_of_notMem hz,Nat.mul_add,Nat.mul_one]
      omega
    · omega

end Gap
