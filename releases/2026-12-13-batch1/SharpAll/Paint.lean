module
public import CactusForms

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} {G : SimpleGraph V} {S A B : Finset V} {x y w : V} {c : V → Bool}

/-- A two-colouring in which x sees both colours. -/
def MixedAt (G : SimpleGraph V) (S : Finset V) (c : V → Bool) (x : V) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, G.Adj x a ∧ G.Adj x b ∧ c a ≠ c b

def paint (S : Finset V) (c : V → Bool) (b : Bool) : Finset V :=
  S.filter (fun a => c a = b)

lemma sees_paint (h : MixedAt G S c x) (b : Bool) : Sees G (paint S c b) x := by
  obtain ⟨u,hu,v,hv,hxu,hxv,hne⟩ := h
  by_cases he : c u = b
  · exact ⟨u,mem_filter.mpr ⟨hu,he⟩,hxu⟩
  · have hf : c v = b := by
      cases hp : c u <;> cases hq : c v <;> cases b <;> simp_all
    exact ⟨v,mem_filter.mpr ⟨hv,hf⟩,hxv⟩

variable [DecidableEq V]

lemma paint_union (S : Finset V) (c : V → Bool) :
    paint S c true ∪ paint S c false = S := by
  ext x
  cases he : c x <;> simp [paint,he]

lemma paint_count (S : Finset V) (c : V → Bool) :
    (paint S c true).card + (paint S c false).card = S.card := by
  have hdis : Disjoint (paint S c true) (paint S c false) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hx').2
    contradiction
  rw [← card_union_of_disjoint hdis,paint_union]

lemma double_one (hu : A ∪ B = S) (h : Sees G S x) :
    ∃ A' B' : Finset V, A ⊆ A' ∧ B ⊆ B' ∧ A' ∪ B' = S ∧
      Sees G A' x ∧ Sees G B' x ∧ A'.card+B'.card ≤ A.card+B.card+1 := by
  obtain ⟨v,hv,ha⟩ := h
  refine ⟨insert v A,insert v B,subset_insert _ _,subset_insert _ _,?_,
    ⟨v,mem_insert_self _ _,ha⟩,⟨v,mem_insert_self _ _,ha⟩,?_⟩
  · rw [insert_union,union_insert,hu,insert_eq_of_mem hv,insert_eq_of_mem hv]
  · rw [← hu] at hv
    rcases mem_union.mp hv with hv|hv
    · rw [insert_eq_of_mem hv]
      have := card_insert_le v B
      omega
    · rw [insert_eq_of_mem hv]
      have := card_insert_le v A
      omega

variable [Fintype V] [DecidableRel G.Adj]

lemma seed_open (hu : A ∪ B = S) (hc : 2*(A.card+B.card) ≤ arcs G S)
    (hx : x ∈ S) (hs : Sees G S x) (hw : w ∉ S) (ha : G.Adj x w)
    (hoff : ∀ v ∈ S, v ≠ x → Sees G A v ∧ Sees G B v) :
    State G 0 S := by
  obtain ⟨v,hv,hxv⟩ := hs
  have hcov {D : Finset V} (h : Sees G D x) (ho : ∀ v ∈ S, v ≠ x → Sees G D v) :
      Covers G D S := by
    intro u hsu
    by_cases e : u = x
    · rwa [e]
    · exact ho _ hsu e
  have hp {D : Finset V} (ho : ∀ v ∈ S, v ≠ x → Sees G D v) :
      Promise G D S := by
    refine .inr ⟨w,hw,⟨_,hx,ha.symm⟩,?_⟩
    apply hcov ⟨w,mem_insert_self _ _,ha⟩
    exact fun v hv hn => sees_mono (ho _ hv hn) (subset_insert _ _)
  rw [← hu] at hv
  rcases mem_union.mp hv with hv|hv
  · exact ⟨A,B,hu,by omega,hcov ⟨_,hv,hxv⟩ (fun v hv he => (hoff v hv he).1),
      hp (fun v hv he => (hoff v hv he).2)⟩
  · exact ⟨B,A,(union_comm _ _).trans hu,by omega,
      hcov ⟨_,hv,hxv⟩ (fun v hv he => (hoff v hv he).2),
      hp (fun v hv he => (hoff v hv he).1)⟩

lemma seed_patched_open (hc : 2*(S.card+1) ≤ arcs G S)
    (hx : x ∈ S) (hs : Sees G S x) (hy : Sees G S y)
    (hw : w ∉ S) (ha : G.Adj x w)
    (hoff : ∀ v ∈ S, v ≠ x → v ≠ y → MixedAt G S c v) :
    State G 0 S := by
  obtain ⟨A,B,hA,hB,hu,hya,hyb,hcost⟩ := double_one (paint_union S c) hy
  have := paint_count S c
  apply seed_open hu (by omega) hx hs hw ha
  intro v hv hn
  by_cases he : v = y
  · rw [he];exact ⟨hya,hyb⟩
  have hm := hoff v hv hn he
  exact ⟨sees_mono (sees_paint hm _) hA,sees_mono (sees_paint hm _) hB⟩

lemma seed_patched_both (hc : 2*(S.card+2) ≤ arcs G S)
    (hx : Sees G S x) (hy : Sees G S y)
    (hoff : ∀ v ∈ S, v ≠ x → v ≠ y → MixedAt G S c v) :
    State G 0 S := by
  obtain ⟨A,B,hA,hB,hu,hxa,hxb,hcost⟩ := double_one (paint_union S c) hx
  obtain ⟨A',B',hA',hB',hu',hya,hyb,hcost'⟩ := double_one hu hy
  have := paint_count S c
  have hg : ∀ v ∈ S, Sees G A' v ∧ Sees G B' v := by
    intro v hv
    by_cases he : v = y
    · rw [he];exact ⟨hya,hyb⟩
    by_cases hf : v = x
    · rw [hf];exact ⟨sees_mono hxa hA',sees_mono hxb hB'⟩
    have hm := hoff v hv hf he
    exact ⟨sees_mono (sees_paint hm _) (Subset.trans hA hA'),
      sees_mono (sees_paint hm _) (Subset.trans hB hB')⟩
  exact ⟨A',B',hu',by omega,fun v hv => (hg v hv).1,.inl (fun v hv => (hg v hv).2)⟩

end Equality
