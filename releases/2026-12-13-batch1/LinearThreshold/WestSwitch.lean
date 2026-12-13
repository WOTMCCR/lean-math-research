module
public import WestBasics

@[expose] public section
namespace West
open Finset
set_option linter.unusedSectionVars false
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "V" => I × J
local notation "Perm" => Equiv.Perm V


theorem choose_swap (P : Finset Perm) (p : Perm) (x : V)
    (hn : 2 * Fintype.card J * (P.card * Fintype.card J) < Fintype.card V) :
    ∃ z : V, (∀ y ∈ neighbors P x, (p z).1 ≠ (p y).1) ∧
             (∀ y ∈ row p (p x).1, z ∉ neighbors P y) := by
  let A := (neighbors P x).biUnion fun y => row p (p y).1
  let B := (row p (p x).1).biUnion fun y => neighbors P y
  have hA : A.card ≤ P.card * Fintype.card J * Fintype.card J := by
    exact (bound_bi _ _ (k := Fintype.card J) (by simp)).trans
      (Nat.mul_le_mul_right _ (neighbors_bound _ _))
  have hB : B.card ≤ Fintype.card J * (P.card * Fintype.card J) := by
    exact (bound_bi _ _ (fun y _ => neighbors_bound P y)).trans (by simp)
  have hlt : (A ∪ B).card < (univ : Finset V).card := by
    rw [card_univ]
    refine lt_of_le_of_lt ((card_union_le _ _).trans (Nat.add_le_add hA hB)) ?_
    convert hn using 1
    ring
  obtain ⟨z,_,hz⟩ := ssubset_iff_of_subset (subset_univ _) |>.mp
    ⟨subset_univ _,fun h => (not_le.mpr hlt) (card_le_card h)⟩
  exact ⟨z, fun y hy e => hz (mem_union_left _ (mem_biUnion.mpr ⟨y,hy,mem_row.mpr e⟩)),
    fun y hy h => hz (mem_union_right _ (mem_biUnion.mpr ⟨y,hy,h⟩))⟩

theorem decrease (P : Finset Perm) (p : Perm)
    (hn : 2 * Fintype.card J * (P.card * Fintype.card J) < Fintype.card V)
    (hbad : 0 < (bad P p).card) :
    ∃ x z : V, (bad P (swap p x z)).card < (bad P p).card := by
  obtain ⟨⟨x,y⟩,hxy⟩ := card_pos.mp hbad
  obtain ⟨hy,e⟩ := mem_bad.mp hxy
  obtain ⟨z,ha,hb⟩ := choose_swap P p x hn
  have hzx : (p z).1 ≠ (p x).1 := by rw [e]; exact ha y hy
  have aux (u v : V) (huv : v ∈ neighbors P u)
      (hu : (swap p x z u).1 = (swap p x z v).1) : u ≠ x ∧ u ≠ z := by
    have hne := (mem_neighbors.mp huv).1
    constructor
    · rintro rfl
      by_cases h : v = z
      · subst v; exact hzx (by simpa [swap] using hu)
      · exact ha v huv (by simpa [swap,Equiv.swap_apply_of_ne_of_ne hne h] using hu)
    · rintro rfl
      by_cases h : v = x
      · subst v; exact hzx (by simpa [swap] using hu.symm)
      · apply hb v _ (neighbors_symm huv)
        exact mem_row.mpr (by simpa [swap,Equiv.swap_apply_of_ne_of_ne h hne] using hu.symm)
  refine ⟨x,z,card_lt_card ?_⟩
  have sub : bad P (swap p x z) ⊆ bad P p := by
    rintro ⟨u,v⟩ h
    obtain ⟨hn',hu⟩ := mem_bad.mp h
    have a := aux u v hn' hu
    have b := aux v u (neighbors_symm hn') hu.symm
    exact mem_bad.mpr ⟨hn',by simpa [swap,Equiv.swap_apply_of_ne_of_ne a.1 a.2,
      Equiv.swap_apply_of_ne_of_ne b.1 b.2] using hu⟩
  exact (ssubset_iff_of_subset sub).mpr
    ⟨(x,y),hxy,fun h => (aux x y hy (mem_bad.mp h).2).1 rfl⟩

theorem near_step (P : Finset Perm) (r : ℕ)
    (hn : 2 * Fintype.card J * (P.card * Fintype.card J) < Fintype.card V) :
    (near P (r+1)).card ≤ (1+Fintype.card V*Fintype.card V)*(near P r).card := by
  let S := (near P r ×ˢ (univ : Finset (V × V)))
  let T := S.image fun a => swap a.1 a.2.1 a.2.2
  have hsub : near P (r+1) ⊆ near P r ∪ T := by
    intro p hp
    by_cases h : (bad P p).card ≤ r
    · exact mem_union_left _ (mem_near.mpr h)
    · obtain ⟨x,z,hxz⟩ := decrease P p hn (by omega)
      have hp' := mem_near.mp hp
      exact mem_union_right _ (mem_image.mpr ⟨(swap p x z,(x,z)),
        mem_product.mpr ⟨mem_near.mpr (by dsimp; omega),mem_univ _⟩,swap_twice _ _ _⟩)
  apply le_trans (card_le_card hsub)
  apply le_trans (card_union_le _ _)
  have ht : T.card ≤ S.card := card_image_le
  apply le_trans (Nat.add_le_add_left ht (near P r).card)
  simp only [S, card_product, card_univ, Fintype.card_prod]
  exact le_of_eq (by ring)

theorem near_le (P : Finset Perm) (r : ℕ)
    (hn : 2 * Fintype.card J * (P.card * Fintype.card J) < Fintype.card V) :
    (near P r).card ≤ (1+Fintype.card V*Fintype.card V)^r * (near P 0).card := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc]
    exact (near_step _ _ hn).trans (Nat.mul_le_mul_left _ ih)

end West
