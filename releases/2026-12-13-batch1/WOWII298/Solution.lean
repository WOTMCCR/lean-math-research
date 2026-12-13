/-
Statement adapted from GraphConjecture298 at Formal Conjectures revision
8d74a57aadafa82413b97f04af34c2b363427eef, Apache-2.0. See LICENSE.
-/
module
public import Cutoff
@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture298

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/--
WOWII [Conjecture 298](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_t(G) \le A(G) + \chi_{C_4}(G),$$
where $\gamma_t(G)$ is the total domination number, $A(G)$ is the annihilation number, and
$\chi_{C_4}(G)$ is $1$ if $G$ contains no $4$-cycle (induced or not) and $0$ otherwise.
-/
theorem conjecture298 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α) :
    G.totalDominationNumber ≤ G.annihilationNumber +
      if ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a then 0 else 1 :=
  by
  classical
  split
  next hs =>
    obtain ⟨a,b,c,d,_,hac,had,hbc,hbd,_,ab,bc,cd,da⟩ := hs
    exact Total.with_square h hn hac had hbc hbd ab bc cd da
  next =>
    exact Total.plus_one h hn

/-- The total domination–annihilation conjecture for every connected nontrivial graph,
including the two-vertex graph. No degree or cycle hypotheses. -/
theorem total_domination_annihilation (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hn : 1 < Fintype.card α) :
    G.totalDominationNumber ≤ G.annihilationNumber + 1 :=
  by
  by_cases hn' : 2 < Fintype.card α
  · exact Total.plus_one h hn'
  obtain ⟨v⟩ := h.nonempty
  have hw : ∑ w ∈ ({v} : Finset α), G.degree w ≤ G.edgeFinset.card := by
    simpa using G.degree_le_card_edgeFinset v
  have ha := Total.annihilation_of_subset G hw
  rw [Finset.card_singleton] at ha
  have := Total.domination_le_card h hn
  omega

/-- A degree-weighted estimate. A leaf has degree exactly one. -/
theorem weighted_domination (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hn : 2 < Fintype.card α) :
    6 * G.totalDominationNumber ≤ 3 * Fintype.card α +
      2 * (Finset.univ.filter fun v => G.degree v = 1).card +
      (Finset.univ.filter fun v => G.degree v = 2).card :=
  Total.weighted_total_counts h hn

/-- A mixed transversal bound: each pair costs two units, each larger constraint one.
Duplicate indexed constraints are allowed. -/
theorem mixed_transversal {V ι : Type*} [DecidableEq V] (X : Finset V) (I : Finset ι)
    (f : ι → Finset V) (h : ∀ i ∈ I, f i ⊆ X ∧ 2 ≤ (f i).card) :
    ∃ D : Finset V, D ⊆ X ∧ (∀ i ∈ I, ∃ x ∈ D, x ∈ f i) ∧
      6 * D.card ≤ 2 * X.card + ∑ i ∈ I, if (f i).card = 2 then 2 else 1 :=
  by
  obtain ⟨D,hd,hb⟩ := Mixed.indexed_cover X I f h
  refine ⟨D ∩ X,Finset.inter_subset_right,?_,?_⟩
  · intro i hi
    obtain ⟨x,hx,hxi⟩ := hd i hi
    exact ⟨x,Finset.mem_inter.mpr ⟨hx,(h i hi).1 hxi⟩,hxi⟩
  · exact (Nat.mul_le_mul_left 6 (Finset.card_le_card Finset.inter_subset_left)).trans hb

end WrittenOnTheWallII.GraphConjecture298
