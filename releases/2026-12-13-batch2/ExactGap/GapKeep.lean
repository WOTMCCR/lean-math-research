module
public import GapLedger

@[expose] public section
namespace Gap
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable {S O B T : Finset V} {d : ℕ} {x : V}


lemma Ledger.keep_cover (h : Ledger G d S O B T) (hx : x ∉ S) :
    ∀ v ∈ O, 2 ≤ inside G (insert x S \ O) v + (if v ∈ rest G x T then 1 else 0) := by
  have ho : x ∉ O := fun hm => hx (h.sub hm)
  have he : insert x S \ O = insert x (S \ O) := by
    ext v
    simp only [mem_sdiff,mem_insert]
    by_cases hv : v = x
    · simp [hv,ho]
    · simp [hv]
  have hz : x ∉ S \ O := fun hm => hx (mem_sdiff.mp hm).1
  intro v hv
  rw [he,inside_insert _ hz]
  have hc := h.cover v hv
  simp only [rest,mem_filter]
  by_cases a : G.Adj x v
  · simp [a]
    split at hc <;> omega
  · simpa [a] using hc

lemma Ledger.keep (h : Ledger G d S O B T) (hd : 2 ≤ d) (hx : x ∉ S)
    (hy : ∃ y ∉ S, G.Adj x y)
    (ht : 0 < inside G T x ∨ inside G B x = 0) :
    Ready G d (insert x S) := by
  have ho : x ∉ O := fun hm => hx (h.sub hm)
  have hb : x ∉ rest G x B := fun hm =>
    hx (mem_sdiff.mp (h.bank (mem_filter.mp hm).1)).1
  refine ⟨O,insert x (rest G x B),rest G x T,?_,?_,?_,?_,h.keep_cover hx,?_⟩
  · exact fun _ hv => mem_insert_of_mem (h.sub hv)
  · intro v hv
    rcases mem_insert.mp hv with rfl|hv
    · exact mem_sdiff.mpr ⟨mem_insert_self _ _, ho⟩
    obtain ⟨a,b⟩ := mem_sdiff.mp (h.bank (mem_filter.mp hv).1)
    exact mem_sdiff.mpr ⟨mem_insert_of_mem a,b⟩
  · exact fun _ hv => h.temp (mem_filter.mp hv).1
  · intro v hv
    rcases mem_union.mp hv with hv|hv
    · rcases mem_insert.mp hv with rfl|hv
      · obtain ⟨y,hy,a⟩ := hy
        exact ⟨y,by simp [hy,a.ne.symm],a⟩
      exact h.remains (mem_union_left _ (mem_filter.mp hv).1) (mem_filter.mp hv).2
    exact h.remains (mem_union_right _ (mem_filter.mp hv).1) (mem_filter.mp hv).2
  · rw [card_insert_of_notMem hx,card_insert_of_notMem hb,excess_insert G d hx]
    have h0 := h.cost
    have hb' := rest_card G x B
    have ht' := rest_card G x T
    have ht'' := congrArg (fun n => (d-2)*n) ht'
    rw [Nat.mul_add] at ht''
    have hc := h.count hy
    have hbudget : inside G B x ≤ (d-2)*inside G T x + (G.degree x - d) := by
      rcases ht with ht|ht
      · have he := Nat.mul_le_mul_left (d-2) ht
        omega
      · omega
    omega

end Gap
