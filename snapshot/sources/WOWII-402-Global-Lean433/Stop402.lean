import Plus402

/-!
A stopping-set lemma. If every low vertex sees zero or at least two high
vertices, then the 2-domination number is at most n - Δ + 1.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000
namespace Stop402
open Finset SimpleGraph Upper402
variable {α : Type*} [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

def multi (L P : Finset α) : Prop := ∀ x ∈ L, x ∉ P → (P.filter (G.Adj x)).card ≠ 1
def witness (L S : Finset α) (r : α) :=
  L.filter (fun x => ¬G.Adj x r ∧ x ≠ r ∧ 0 < (S.filter (G.Adj x)).card)

/-- For any nonempty subset S in which every nonempty subset has a singleton
witness, one of its vertices misses at least |S|-1 distinct touched rows. -/
theorem deficient (L S : Finset α) (hs : S.Nonempty)
    (minimal : ∀ U ⊆ S, U.Nonempty → ¬ multi G L U) :
    ∃ r ∈ S, S.card ≤ (witness G L S r).card + 1 := by
  induction S using Finset.strongInductionOn
  · rename_i S ih
    by_cases one : S.card ≤ 1
    · obtain ⟨x,hx⟩ := hs
      exact ⟨x,hx,by omega⟩
    have bad := minimal S Subset.rfl hs
    unfold multi at bad
    push Not at bad
    obtain ⟨x,hx,hxs,he⟩ := bad
    obtain ⟨z,hz⟩ := card_eq_one.mp he
    have zS : z ∈ S := (mem_filter.mp (show z ∈ S.filter (G.Adj x) by rw [hz];simp)).1
    let U := S.erase z
    have su : U ⊆ S := erase_subset _ _
    have size : U.card = S.card-1 := card_erase_of_mem zS
    obtain ⟨r,hr,hn⟩ := ih U (erase_ssubset zS) (card_pos.mp (by omega))
      (fun A hA => minimal A (hA.trans su))
    have empty (y : α) (hy : y ∈ U) : ¬G.Adj x y := by
      intro h
      have e : y ∈ S.filter (G.Adj x) := mem_filter.mpr ⟨su hy,h⟩
      rw [hz,mem_singleton] at e
      exact (mem_erase.mp hy).1 e
    have xn : x ∉ witness G L U r := by
      intro h
      obtain ⟨y,hy⟩ := card_pos.mp (mem_filter.mp h).2.2.2
      exact empty y (mem_filter.mp hy).1 (mem_filter.mp hy).2
    have sub : insert x (witness G L U r) ⊆ witness G L S r := by
      apply insert_subset
      · exact mem_filter.mpr ⟨hx,empty r hr,fun e => hxs (e ▸ su hr),by omega⟩
      intro y hy
      obtain ⟨h₁,h₂,h₄,h₃⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨h₁,h₂,h₄,h₃.trans_le (card_le_card (filter_subset_filter _ su))⟩
    have c := card_le_card sub
    rw [card_insert_of_notMem xn] at c
    exact ⟨r,su hr,by omega⟩

theorem stop (L H : Finset α) (hh : H.Nonempty) (h : multi G L H) :
    ∃ P ⊆ H, P.Nonempty ∧ multi G L P ∧
      ∀ z ∈ P, ∃ r ∈ P, (P.card ≤ 1 ∨ r ≠ z) ∧ P.card ≤ (witness G L P r).card + 2 := by
  classical
  let choices := H.powerset.filter (fun P => P.Nonempty ∧ multi G L P)
  have ex : H ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hh,h⟩
  obtain ⟨P,hp,least⟩ := exists_min_image choices Finset.card ⟨H,ex⟩
  obtain ⟨ps,pn,pm⟩ := mem_filter.mp hp
  have ph := mem_powerset.mp ps
  refine ⟨P,ph,pn,pm,?_⟩
  intro z hz
  by_cases one : P.card ≤ 1
  · exact ⟨z,hz,.inl one,by omega⟩
  have sz := card_erase_of_mem hz
  have sub := erase_subset z P
  have min : ∀ U ⊆ P.erase z, U.Nonempty → ¬multi G L U := by
    intro U hu he hc
    have cmp := least U (mem_filter.mpr
      ⟨mem_powerset.mpr ((hu.trans sub).trans ph),he,hc⟩)
    have c := card_le_card hu
    omega
  obtain ⟨r,hr,hd⟩ := deficient G L (P.erase z) (card_pos.mp (by omega)) min
  have inc : witness G L (P.erase z) r ⊆ witness G L P r := by
    intro y hy
    obtain ⟨h₁,h₂,h₄,h₃⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨h₁,h₂,h₄,h₃.trans_le (card_le_card (filter_subset_filter _ sub))⟩
  have c := card_le_card inc
  exact ⟨r,sub hr,.inr (mem_erase.mp hr).1,by omega⟩

variable [Fintype α]
def cold (L P : Finset α) := L.filter (fun x => (P.filter (G.Adj x)).card=0)

omit [Fintype α] in
theorem remaining (L P : Finset α) (pm : multi G L P) (D : Finset α)
    (hd : P ∪ cold G L P ⊆ D) (x : α) (hx : x ∈ L) (hn : x ∉ D) :
    2 ≤ (D.filter (G.Adj x)).card := by
  have h : (P.filter (G.Adj x)).card ≠ 0 :=
    fun e => hn (hd (mem_union_right _ (mem_filter.mpr ⟨hx,e⟩)))
  have ne := pm _ hx (fun e => hn (hd (mem_union_left _ e)))
  exact (show 2 ≤ (P.filter (G.Adj x)).card by omega).trans
    (card_le_card (filter_subset_filter _ (subset_union_left.trans hd)))

theorem high_cover (D : Finset α) (sz : Fintype.card α + 1 ≤ D.card + G.maxDegree)
    (x : α) (hm : x ∈ maxLayer G) (hn : x ∉ D) :
    2 ≤ (D.filter (G.Adj x)).card := by
  have ex : D ∩ G.neighborFinset x = D.filter (G.Adj x) := by
    ext y; simp
  have eq := card_union_add_card_inter D (G.neighborFinset x)
  rw [ex,card_neighborFinset_eq_degree,(mem_filter.mp hm).2] at eq
  have sub : D ∪ G.neighborFinset x ⊆ univ.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact (mem_union.mp hy).elim hn (by simp)
  have h := card_le_card sub
  rw [card_erase_of_mem (mem_univ x),card_univ] at h
  have e := Fintype.card_pos_iff.mpr (show Nonempty α from ⟨x⟩)
  omega

theorem row_budget (L P : Finset α) (r : α) (hr : r ∈ maxLayer G) (hrp : r ∈ P)
    (W : Finset α) (outside : ∀ x ∈ W, x ∉ L ∧ ¬G.Adj r x) :
    (witness G L P r).card + (cold G L P).card + W.card + G.maxDegree ≤ Fintype.card α := by
  let A := witness G L P r
  let B := cold G L P
  have ab : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x ha hb
    exact (ne_of_gt (mem_filter.mp ha).2.2.2) (mem_filter.mp hb).2
  have aw : Disjoint (A ∪ B) W := by
    apply Finset.disjoint_left.mpr
    intro x ha hb
    exact (outside _ hb).1 ((mem_union.mp ha).elim
      (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1))
  have an : Disjoint ((A ∪ B) ∪ W) (G.neighborFinset r) := by
    apply Finset.disjoint_left.mpr
    intro x ha hb
    have h := (G.mem_neighborFinset r x).mp hb
    rcases mem_union.mp ha with e|e
    · rcases mem_union.mp e with hx|hx
      · exact (mem_filter.mp hx).2.1 h.symm
      have hpos := card_pos.mpr (show (P.filter (G.Adj x)).Nonempty from
        ⟨r,mem_filter.mpr ⟨hrp,h.symm⟩⟩)
      exact (ne_of_gt hpos) (mem_filter.mp hx).2
    · exact (outside _ e).2 h
  have h := card_le_univ (((A ∪ B) ∪ W) ∪ G.neighborFinset r)
  rw [card_union_of_disjoint an,card_union_of_disjoint aw,card_union_of_disjoint ab,
    card_neighborFinset_eq_degree,(mem_filter.mp hr).2] at h
  exact h

theorem universal [Nonempty α] (hX : (X G).card = 0) :
    G.kDominationNumber 2 + G.maxDegree ≤ Fintype.card α + 1 := by
  let H := maxLayer G
  let L := univ \ H
  obtain ⟨x,hx⟩ := G.exists_maximal_degree_vertex
  have hx' : x ∈ H := mem_filter.mpr ⟨mem_univ _,hx.symm⟩
  have mh : multi G L H := by
    intro y _ _ h
    have pos : 0 < (X G).card := card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    omega
  obtain ⟨P,ph,pn,pm,rules⟩ := stop G L H ⟨x,hx'⟩ mh
  obtain ⟨z,hz⟩ := pn
  obtain ⟨r,hr,_,rr⟩ := rules z hz
  have out : ∀ y ∈ ({r} : Finset α), y ∉ L ∧ ¬G.Adj r y := by
    rintro y hy
    have := mem_singleton.mp hy
    subst y
    exact ⟨fun h => (mem_sdiff.mp h).2 (ph hr),by simp⟩
  have count := row_budget G L P r (ph hr) hr _ out
  rw [card_singleton] at count
  have c := card_union_le P (cold G L P)
  by_cases hd : 1 ≤ G.maxDegree
  · obtain ⟨D,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ (P ∪ cold G L P))
      (show (P ∪ cold G L P).card ≤ Fintype.card α+1-G.maxDegree by omega)
      (by rw [card_univ]; omega)
    have dmax : G.maxDegree ≤ Fintype.card α := by
      have b := card_le_univ (G.neighborFinset r)
      rw [card_neighborFinset_eq_degree,(mem_filter.mp (ph hr)).2] at b
      exact b
    have good : G.IsKDominating 2 D := by
      intro y hy
      by_cases e : y ∈ H
      · exact high_cover G D (by omega) _ e hy
      exact remaining G L P pm D sub _ (mem_sdiff.mpr ⟨mem_univ _,e⟩) hy
    have b := G.kDominationNumber_le_of_isKDominating good
    omega
  have b := G.kDominationNumber_le_of_isKDominating
    (show G.IsKDominating 2 univ by simp [IsKDominating])
  rw [card_univ] at b
  omega

#print axioms deficient
#print axioms stop
#print axioms universal
end Stop402
