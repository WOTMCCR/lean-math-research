module
public import GapArcs

@[expose] public section
namespace Gap
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]


def excess (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (S : Finset V) : ℕ :=
  ∑ v ∈ S, (G.degree v - d)

/-- Vertices in O have been omitted from the dominating set. T are the
temporary exceptions waiting for a second retained neighbor. B are retained
frontier vertices carrying one unpaid unit. -/
structure Ledger (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (S O B T : Finset V) : Prop where
  sub : O ⊆ S
  bank : B ⊆ S \ O
  temp : T ⊆ O
  outside : ∀ v ∈ B ∪ T, ∃ y ∉ S, G.Adj v y
  cover : ∀ v ∈ O, 2 ≤ inside G (S \ O) v + (if v ∈ T then 1 else 0)
  cost : S.card + (d-2)*T.card ≤ d*O.card + excess G d S + B.card

def Ready (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (S : Finset V) : Prop :=
  ∃ O B T, Ledger G d S O B T

variable {S O B T : Finset V} {d : ℕ} {x : V}

omit [Fintype V] [DecidableEq V] in
lemma inside_mono {A D : Finset V} (h : A ⊆ D) (x : V) :
    inside G A x ≤ inside G D x :=
  card_le_card (filter_subset_filter _ h)

omit [Fintype V] [DecidableEq V] in
lemma inside_zero {A : Finset V} (h : inside G A x = 0) {v : V} (hv : v ∈ A) :
    ¬ G.Adj x v := by
  intro a
  have h' : 0 < inside G A x := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,a⟩⟩
  omega

def rest (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (A : Finset V) : Finset V :=
  A.filter (fun v => ¬ G.Adj x v)

omit [Fintype V] [DecidableEq V] in
lemma rest_card (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (A : Finset V) :
    inside G A x + (rest G x A).card = A.card :=
  card_filter_add_card_filter_not _

lemma excess_insert (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) (hx : x ∉ S) :
    excess G d (insert x S) = G.degree x - d + excess G d S := by
  rw [excess,excess,sum_insert hx]

lemma Ledger.count (h : Ledger G d S O B T) (hy : ∃ y ∉ S, G.Adj x y) :
    inside G B x + inside G T x + 1 ≤ G.degree x := by
  have hd : Disjoint B T := disjoint_left.mpr fun _ hb ht => (mem_sdiff.mp (h.bank hb)).2 (h.temp ht)
  have hu : inside G B x + inside G T x = inside G (B ∪ T) x := by
    rw [inside_sum,inside_sum,inside_sum,sum_union hd]
  rw [hu,← G.card_neighborFinset_eq_degree]
  obtain ⟨y,hy,ha⟩ := hy
  apply card_lt_card
  refine ⟨fun v hv => (G.mem_neighborFinset x v).mpr (mem_filter.mp hv).2,?_⟩
  intro hh
  have hm := (mem_filter.mp (hh ((G.mem_neighborFinset x y).mpr ha))).1
  exact hy ((mem_union.mp hm).elim (fun a => (mem_sdiff.mp (h.bank a)).1)
    (fun a => h.sub (h.temp a)))

lemma Ledger.remains (h : Ledger G d S O B T) {v : V} (hv : v ∈ B ∪ T)
    (hna : ¬ G.Adj x v) : ∃ y ∉ insert x S, G.Adj v y := by
  obtain ⟨y,hy,a⟩ := h.outside v hv
  have hn : y ≠ x := by rintro rfl; exact hna a.symm
  exact ⟨y, by simp [hy,hn],a⟩

end Gap
