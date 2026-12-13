module
public import XPlate

@[expose] public section
namespace Gap.Chain
open Finset SimpleGraph


open CGap
variable {c i : ℕ} {C : Ring (graph c)} {x y : V c}

def stone (i : Fin c) (j : ℕ) : V c :=
  ⟨6*i.val + (j%4+1),by omega⟩

def loop4 (i : Fin c) : Ring (graph c) where
  n := 4
  vertex := stone i
  size := by decide
  inj := by
    intro j hj k hk he
    have ht := congrArg Fin.val he
    unfold stone at ht
    dsimp only at ht
    omega
  edge := by
    intro j hj
    change (stone i (right 4 j)).val ∈ row c (stone i j).val
    have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · change 6*i.val+2 ∈ row c (6*i.val+1)
      simp [form1 i.isLt]
    · change 6*i.val+3 ∈ row c (6*i.val+2)
      simp [form2 i.isLt]
    · change 6*i.val+4 ∈ row c (6*i.val+3)
      simp [form3 i.isLt]
    · change 6*i.val+1 ∈ row c (6*i.val+4)
      simp [form4 i.isLt]

lemma stone_in (i : Fin c) : stone i 0 ∈ plate c i.val := by
  rw [on_plate]
  unfold stone
  dsimp only
  omega

lemma loop4_plate (i : Fin c) : (loop4 i).verts = plate c i.val := by
  obtain ⟨j,hj,he⟩ := square (loop4 i)
  have hp := (loop4 i).zero_in
  rw [he] at hp
  rw [he,disjoint_index hp (stone_in i)]

lemma exact_count (c : ℕ) : (rare (graph c)).card = c := by
  classical
  let f : Fin c → Finset (V c) := fun i => plate c i.val
  have hf : Function.Injective f := by
    intro i j he
    have h : stone i 0 ∈ f j := he ▸ show stone i 0 ∈ f i from stone_in i
    exact Fin.ext (disjoint_index (stone_in i) h)
  have hu : rare (graph c) = univ.image f := by
    ext S
    unfold rare
    constructor
    · intro h
      obtain ⟨C,rfl,_,_⟩ := (mem_filter.mp h).2
      obtain ⟨j,hj,he⟩ := square C
      exact mem_image.mpr ⟨⟨j,hj⟩,mem_univ _,he.symm⟩
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),loop4 i,loop4_plate i,
        by change 4%3=1;decide,_,stone_in i,?_⟩
      intro x hx _
      have h := on_plate.mp hx
      rw [degree,ite_eq_right (show ¬ outer c x.val by unfold outer;omega)]
  rw [hu,card_image_of_injective _ hf,card_univ,Fintype.card_fin]

theorem sharp (c : ℕ) : (graph c).kDominationNumber 2 =
    (graph c).annihilationNumber + 1 + c/3 := by
  have hn : 1 < Fintype.card (V c) := by rw [Fintype.card_fin];omega
  have hG := connected c
  have hc := (cactus c).separated hG
  obtain ⟨z,L,h⟩ := color hc (joined_univ hG) (fun _ => .two)
  have hu := (h.test hc hG hn).2.2.2
  have he := h.count hc
  rw [exact_count] at he
  have := lower c
  have := ann c
  omega

end Gap.Chain
