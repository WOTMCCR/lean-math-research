module
public import TriangleBound
@[expose] public section

/-! Elementary triangle counts by unordered neighbor pairs. -/
noncomputable section
open Finset SimpleGraph
namespace TriangleSpectrum

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def pairs (U : Finset V) : Finset (Finset V) :=
  (U.powersetCard 2).filter fun A => G.IsClique A

omit [Fintype V] in
lemma mem_pairs {A U : Finset V} :
    A ∈ pairs G U ↔ A ⊆ U ∧ A.card = 2 ∧ G.IsClique A := by
  simp only [pairs, mem_filter, mem_powersetCard, and_assoc]

omit [Fintype V] in
lemma pair_mem {x y : V} {U : Finset V} :
    {x,y} ∈ pairs G U ↔ x ∈ U ∧ y ∈ U ∧ G.Adj x y := by
  rw [mem_pairs]
  by_cases h : x = y
  · subst y
    simp
  · simp [h, insert_subset_iff, and_assoc]

omit [Fintype V] in
lemma pairs_cases {A U : Finset V} (h : A ∈ pairs G U) :
    ∃ x ∈ U, ∃ y ∈ U, G.Adj x y ∧ A = {x,y} := by
  obtain ⟨x,y,_,rfl⟩ := card_eq_two.mp ((mem_pairs G).mp h).2.1
  obtain ⟨hx,hy,hxy⟩ := (pair_mem G).mp h
  exact ⟨x,hx,y,hy,hxy,rfl⟩

lemma triangle_pairs (v : V) :
    G.numTrianglesAtVertex v = (pairs G (G.neighborFinset v)).card := by
  unfold numTrianglesAtVertex
  refine card_bij (fun A _ => A.erase v) ?_ ?_ ?_
  · intro A hA
    obtain ⟨hA,hv⟩ := mem_filter.mp hA
    have hc := mem_cliqueFinset_iff.mp hA
    apply (mem_pairs G).mpr
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨hne, hx⟩ := mem_erase.mp hx
      exact (G.mem_neighborFinset v x).mpr (hc.isClique hv hx (Ne.symm hne))
    · rw [card_erase_of_mem hv, hc.card_eq]
    · intro x hx y hy hne
      exact hc.isClique (mem_erase.mp hx).2 (mem_erase.mp hy).2 hne
  · intro A hA B hB he
    have h := congrArg (insert v) he
    simpa [insert_erase (mem_filter.mp hA).2, insert_erase (mem_filter.mp hB).2] using h
  · intro A hA
    obtain ⟨hsub,hcard,hcl⟩ := (mem_pairs G).mp hA
    have hv : v ∉ A := fun h => G.notMem_neighborFinset_self v (hsub h)
    have ht : G.IsNClique 2 A := ⟨hcl,hcard⟩
    have he : G.IsNClique 3 (insert v A) :=
      ht.insert fun x hx => (G.mem_neighborFinset v x).mp (hsub hx)
    exact ⟨insert v A, mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr he, mem_insert_self _ _⟩,
      erase_insert hv⟩

omit [Fintype V] in
lemma pairs_clique (U : Finset V) (hU : G.IsClique U) :
    (pairs G U).card = U.card.choose 2 := by
  have he : pairs G U = U.powersetCard 2 := by
    apply filter_true_of_mem
    intro A hA x hx y hy hne
    have hs := (mem_powersetCard.mp hA).1
    exact hU (hs hx) (hs hy) hne
  rw [he,card_powersetCard]

omit [Fintype V] in
lemma pairs_insert (U : Finset V) (w : V) (hw : w ∉ U) :
    (pairs G (insert w U)).card = (pairs G U).card + (U.filter (G.Adj w)).card := by
  let A := (U.filter (G.Adj w)).image fun x => ({w,x} : Finset V)
  have hi : Set.InjOn (fun x => ({w,x} : Finset V)) (U.filter (G.Adj w) : Set V) := by
    intro x hx y _ he
    change ({w,x} : Finset V) = {w,y} at he
    have hn := (mem_filter.mp hx).2.ne.symm
    have hm : x ∈ ({w,y} : Finset V) := by rw [← he]; simp
    simpa [hn] using hm
  have hd : Disjoint (pairs G U) A := by
    apply Finset.disjoint_left.mpr
    intro B hB hBA
    obtain ⟨x,_,rfl⟩ := mem_image.mp hBA
    exact hw ((pair_mem G).mp hB).1
  have he : pairs G (insert w U) = pairs G U ∪ A := by
    ext B
    constructor
    · intro hB
      obtain ⟨x,hx,y,hy,hxy,rfl⟩ := pairs_cases G hB
      rcases mem_insert.mp hx with rfl | hxU
      · have hyU := (mem_insert.mp hy).resolve_left hxy.ne.symm
        exact mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr ⟨hyU,hxy⟩,rfl⟩)
      rcases mem_insert.mp hy with rfl | hyU
      · exact mem_union_right _ (mem_image.mpr
          ⟨x,mem_filter.mpr ⟨hxU,hxy.symm⟩,pair_comm _ _⟩)
      exact mem_union_left _ ((pair_mem G).mpr ⟨hxU,hyU,hxy⟩)
    · intro hB
      rcases mem_union.mp hB with h | h
      · obtain ⟨x,hx,y,hy,hxy,rfl⟩ := pairs_cases G h
        exact (pair_mem G).mpr ⟨mem_insert_of_mem hx,mem_insert_of_mem hy,hxy⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨hx,hwx⟩ := mem_filter.mp hx
      exact (pair_mem G).mpr ⟨mem_insert_self _ _,mem_insert_of_mem hx,hwx⟩
  rw [he, card_union_of_disjoint hd]
  exact congrArg _ (card_image_of_injOn hi)

/-- Moving between two adjacent positions in a nested-neighborhood ordering:
all old triangles correspond, and the additional ones use the new neighbor. -/
lemma nested_increment (a b w : V) (hab : G.Adj a b)
    (haw : ¬ G.Adj a w) (hbw : G.Adj b w) (hwa : w ≠ a)
    (h : ∀ z, z ≠ a → z ≠ b → z ≠ w → (G.Adj a z ↔ G.Adj b z)) :
    G.numTrianglesAtVertex b = G.numTrianglesAtVertex a +
      (G.neighborFinset b ∩ G.neighborFinset w).card := by
  let C := (G.neighborFinset a).erase b
  have ha : a ∉ C := by simp [C]
  have hb : b ∉ C := by simp [C]
  have hw : w ∉ insert a C := by
    simp [C,hwa,haw]
  have he : G.neighborFinset b = insert w (insert a C) := by
    ext z
    by_cases za : z = a
    · subst z; simp [hab.symm]
    by_cases zb : z = b
    · subst z; simp [C,hab.ne.symm,hbw.ne]
    by_cases zw : z = w
    · subst z; simp [hbw]
    simp [C,za,zb,zw,h z za zb zw]
  have he' : G.neighborFinset a = insert b C := (insert_erase ((G.mem_neighborFinset a b).mpr hab)).symm
  have hfa : C.filter (G.Adj a) = C := by
    apply filter_true_of_mem
    intro z hz
    exact (G.mem_neighborFinset a z).mp (mem_erase.mp hz).2
  have hfb : C.filter (G.Adj b) = C := by
    apply filter_true_of_mem
    intro z hz
    exact (G.mem_neighborFinset b z).mp (he.symm ▸ mem_insert_of_mem (mem_insert_of_mem hz))
  have hfw : (insert a C).filter (G.Adj w) = G.neighborFinset b ∩ G.neighborFinset w := by
    rw [he]
    ext z
    by_cases hz : z = w
    · subst z; simp
    simp
  rw [triangle_pairs, triangle_pairs, he, he', pairs_insert G _ _ hw,
    pairs_insert G C a ha, pairs_insert G C b hb, hfa, hfb, hfw, he]

end TriangleSpectrum
