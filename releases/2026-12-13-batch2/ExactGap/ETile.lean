module
public import OThreeEnd

@[expose] public section
namespace Gap.Order.Three
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {J L : Finset V} {n : ℕ}

structure Pattern (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ)
    (S : Finset V) (P : Finset (Finset V)) : Prop where
  tile : ∀ A ∈ P, A ⊆ S ∧ A.card = 4 ∧ ∀ v ∈ A, k v = 3 ∧ inside G A v = 2
  dis : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B
  rest : ∀ x ∈ S, (∀ A ∈ P, x ∉ A) → k x ≤ 1

def Tiling (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (S : Finset V) : Prop :=
  ∃ P : Finset (Finset V), Pattern G k S P ∧ arcs G S + 2 = 2*S.card + 2*P.card

omit [DecidableEq V] in
lemma bead (G : SimpleGraph V) [DecidableRel G.Adj] (hk : k x ≤ 1) : Tiling G k {x} := by
  refine ⟨∅,⟨by simp,by simp,?_⟩,?_⟩
  · intro v hv _
    rw [mem_singleton.mp hv]
    exact hk
  · simp [arcs,inside_self]

omit [DecidableEq V] in
lemma ring_tile (hc : S.card = 4) (hd : ∀ v ∈ S, inside G S v = 2)
    (hk : ∀ v ∈ S, k v = 3) : Tiling G k S := by
  refine ⟨{S},⟨?_,?_,?_⟩,?_⟩
  · intro A hA
    rw [mem_singleton.mp hA]
    exact ⟨Subset.refl _,hc,fun v hv => ⟨hk v hv,hd v hv⟩⟩
  · intro A hA B hB h
    exact False.elim (h ((mem_singleton.mp hA).trans (mem_singleton.mp hB).symm))
  · exact fun _ hx h => False.elim (h S (mem_singleton_self _) hx)
  · unfold arcs
    rw [sum_congr rfl (g:=fun _ => 2) hd,sum_const,smul_eq_mul,hc,card_singleton]

lemma tile_join (ha : Tiling G k A) (hb : Tiling G k B)
    (hs : Split S A B) (hc : edgesBetween G A B = 1) : Tiling G k S := by
  obtain ⟨P,hp,he⟩ := ha
  obtain ⟨Q,hq,hf⟩ := hb
  have hd : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro T ht ht'
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < T.card by rw [(hp.tile T ht).2.1];decide)
    exact Finset.disjoint_left.mp hs.dis ((hp.tile _ ht).1 hv) ((hq.tile _ ht').1 hv)
  refine ⟨P ∪ Q,⟨?_,?_,?_⟩,?_⟩
  · intro T ht
    rcases mem_union.mp ht with ht|ht
    · exact ⟨(hp.tile _ ht).1.trans hs.sub,(hp.tile _ ht).2⟩
    · exact ⟨(hq.tile _ ht).1.trans hs.flip.sub,(hq.tile _ ht).2⟩
  · intro T ht R hr hn
    rcases mem_union.mp ht with ht|ht <;> rcases mem_union.mp hr with hr|hr
    · exact hp.dis _ ht _ hr hn
    · exact Disjoint.mono (hp.tile _ ht).1 (hq.tile _ hr).1 hs.dis
    · exact Disjoint.mono (hq.tile _ ht).1 (hp.tile _ hr).1 hs.dis.symm
    · exact hq.dis _ ht _ hr hn
  · intro v hv hn
    rw [← hs.join] at hv
    rcases mem_union.mp hv with hv|hv
    · exact hp.rest v hv (fun T ht => hn T (mem_union_left _ ht))
    · exact hq.rest v hv (fun T ht => hn T (mem_union_right _ ht))
  · rw [← hs.join,arcs_union _ hs.dis,card_union_of_disjoint hs.dis,
      card_union_of_disjoint hd,hc]
    omega

end Gap.Order.Three
