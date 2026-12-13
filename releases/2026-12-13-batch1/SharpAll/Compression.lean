module
public import CycleBudget
public import StepCounts

@[expose] public section

namespace Equality.Ring
open Finset SimpleGraph Total

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] {C : Ring G}
  {U D A : Finset V} {i : ℕ}

def marks (C : Ring G) (D : Finset V) (i : ℕ) : ℕ := if C.vertex i ∈ D then 1 else 0

lemma marks_count (C : Ring G) (D : Finset V) :
    ∑ i ∈ range C.n, C.marks D i = (D ∩ C.verts).card := by
  have he : C.verts.filter (fun x => x ∈ D) = D ∩ C.verts := by
    ext x; simp [and_comm]
  unfold marks
  rw [← he,← C.sum_verts (fun x => if x ∈ D then 1 else 0)]
  rw [sum_boole]; rfl

lemma marks_hit (hG : SeparatedCycles G) (hi : i < C.n)
    (h : ∃ y ∈ D, y ∈ C.verts ∧ G.Adj (C.vertex i) y) :
    Hit C.n (C.marks D) i := by
  obtain ⟨y,hy,hcy,ha⟩ := h
  obtain ⟨_,ht⟩ := get_labels hG C
  rcases ht.on_cycle hi hcy ha with rfl | rfl
  · simp [Hit,marks,hy]
  · simp [Hit,marks,hy]

lemma marked_off (hG : SeparatedCycles G) (ht : C.terminal U)
    (hD : AllSeen G U D) (i : ℕ) (hi : i < C.n) (hne : i ≠ 0) :
    Hit C.n (C.marks D) i := by
  obtain ⟨y,hy,ha⟩ := hD.2 _ (ht.1 (C.mem hi))
  refine marks_hit hG hi ⟨y,hy,?_,ha⟩
  by_contra hn
  exact ht.2.2 i hi hne ⟨y,hD.1 hy,hn,ha⟩

lemma marked_all (hG : SeparatedCycles G) (ht : C.terminal U)
    (hD : AllSeen G U D) (hn : ¬Sees G (D \ C.verts) (C.vertex 0))
    (i : ℕ) (hi : i < C.n) : Hit C.n (C.marks D) i := by
  by_cases h : i = 0
  · subst i
    obtain ⟨y,hy,ha⟩ := hD.2 _ (ht.1 C.zero_in)
    refine marks_hit hG hi ⟨y,hy,?_,ha⟩
    by_contra hny
    exact hn ⟨_,mem_sdiff.mpr ⟨hy,hny⟩,ha⟩
  · exact marked_off hG ht hD i hi h

lemma strict_bare [DecidableRel G.Adj] (C : Ring G) (hG : SeparatedCycles G)
    (hl : C.n%4 ≠ 0) : Strict G C.verts := by
  intro D hD
  have hc : ∀ i < C.n, Hit C.n (C.marks D) i := by
    intro i hi
    obtain ⟨y,hy,ha⟩ := hD.2 _ (C.mem hi)
    exact marks_hit hG hi ⟨_,hy,hD.1 hy,ha⟩
  have he := C.marks_count D
  rw [inter_eq_left.mpr hD.1] at he
  rw [C.budget_bare hG]
  by_cases hn : C.n%4 = 2
  · have := full_count hn hc;omega
  · have := all_count hc;omega

lemma prune_cover (ht : C.terminal U) (hD : AllSeen G U D) (hs : A ⊆ C.prune U)
    (hk : D \ C.verts ⊆ A) (hr : C.vertex 0 ∈ A) (ha : Sees G A (C.vertex 0)) :
    AllSeen G (C.prune U) A := by
  refine ⟨hs,?_⟩
  intro x hx
  rcases mem_insert.mp hx with he|hx
  · rw [he]
    exact ⟨_,hr,C.first_edge.symm⟩
  rcases mem_insert.mp hx with he|hx
  · rw [he]; exact ha
  obtain ⟨y,hy,hxy⟩ := hD.2 _ (mem_sdiff.mp hx).1
  refine ⟨y,?_,hxy⟩
  rcases mem_insert.mp (prune_out ht hx (hD.1 hy) hxy) with he|he
  · rwa [he]
  · exact hk (mem_sdiff.mpr ⟨hy,(mem_sdiff.mp he).2⟩)

lemma compress (hG : SeparatedCycles G) (ht : C.terminal U)
    (hl : C.n%4 = 2) (hD : AllSeen G U D) :
    ∃ A, AllSeen G (C.prune U) A ∧ A.card + 2*(C.n/4) ≤ D.card := by
  let E := D \ C.verts
  let F := insert (C.vertex 0) E
  have hes : E ⊆ C.prune U := by
    intro x hx
    have he := mem_sdiff.mp hx
    exact C.kept (mem_sdiff.mpr ⟨hD.1 he.1,he.2⟩)
  have hfs : F ⊆ C.prune U := insert_subset (C.retained U) hes
  have he : E ⊆ F := subset_insert _ _
  have hf : C.vertex 0 ∈ F := mem_insert_self _ _
  have hfc : F.card ≤ (D \ C.verts).card + 1 := card_insert_le _ _
  have hcount := card_inter_add_card_sdiff D C.verts
  have hsum := C.marks_count D
  by_cases ha : Sees G E (C.vertex 0)
  · have hbound := relaxed_count hl (marked_off hG ht hD)
    exact ⟨F,prune_cover ht hD hfs he hf (sees_mono ha he),by omega⟩
  have hbound := full_count hl (marked_all hG ht hD ha)
  have hx := card_insert_le (C.vertex 1) F
  exact ⟨insert (C.vertex 1) F,prune_cover ht hD (insert_subset (C.leaf U) hfs)
    (Subset.trans he (subset_insert _ _)) (mem_insert_of_mem hf)
    ⟨_,mem_insert_self _ _,C.first_edge⟩,by omega⟩

end Equality.Ring
