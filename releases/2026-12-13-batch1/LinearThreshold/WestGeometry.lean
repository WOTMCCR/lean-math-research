module
public import WestSelect

@[expose] public section
namespace West
open Finset
set_option linter.unusedSectionVars false
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "V" => I × J
local notation "Perm" => Equiv.Perm V


theorem no_small_hit (P : Finset Perm) {t : ℕ} (ht : t ≤ Fintype.card V)
    (hsv : survivors t P = ∅)
    (D : Finset V) (hd : ∀ p ∈ P, ∀ i, ∃ x ∈ D, x ∈ row p i) :
    t < D.card := by
  by_contra! h
  obtain ⟨E,hE,_,he⟩ := exists_subsuperset_card_eq (subset_univ D) h (by simpa using ht)
  have hmem : E ∈ survivors t P := by
    refine mem_filter.mpr ⟨mem_family.mpr he,?_⟩
    intro p hp
    refine mem_filter.mpr ⟨mem_family.mpr (by rw [card_image_of_injective _ p.injective,he]),?_⟩
    intro i
    obtain ⟨x,hx,hxr⟩ := hd p hp i
    refine ⟨(p x).2,mem_fiber.mpr ?_⟩
    rw [← mem_row.mp hxr]
    exact mem_image_of_mem p (hE hx)
  rw [hsv] at hmem
  exact notMem_empty _ hmem

theorem realize (P : Finset Perm) {d t : ℕ} (hp : P.card = d) (hcl : clear P)
    (hj : 1 < Fintype.card J) (ht : t ≤ Fintype.card V) (hsv : survivors t P = ∅) :
    ∃ F : Finset (Finset V),
      F.card = d * Fintype.card I ∧
      (∀ E ∈ F, E.card = Fintype.card J) ∧
      (∀ E ∈ F, ∀ H ∈ F, E ≠ H → (E ∩ H).card ≤ 1) ∧
      (∀ x : V, (F.filter (fun E => x ∈ E)).card = d) ∧
      (∃ R : Fin d × I → Finset V, Function.Injective R ∧ F = univ.image R ∧
        ∀ c x, ∃! i, x ∈ R (c,i)) ∧
      ∀ D : Finset V, (∀ E ∈ F, ∃ x ∈ D, x ∈ E) → t < D.card := by
  let e : Fin d ≃ ↥P := (Fintype.equivFinOfCardEq ((Fintype.card_coe P).trans hp)).symm
  let f := fun c => (e c).val
  have hinj : Function.Injective f := fun c c' h => e.injective (Subtype.ext h)
  let R : Fin d × I → Finset V := fun a => row (f a.1) a.2
  have hr (a : Fin d × I) : (R a).card = Fintype.card J := row_card _ _
  have same {a : Fin d × I} {x y : V} (hx : x ∈ R a) (hy : y ∈ R a) :
      (f a.1 x).1 = (f a.1 y).1 := (mem_row.mp hx).trans (mem_row.mp hy).symm
  have strong {a b : Fin d × I} {x y : V} (hx : x ∈ R a) (hy : y ∈ R a)
      (hx' : x ∈ R b) (hy' : y ∈ R b) (hne : x ≠ y) : a = b := by
    have hfc : f a.1 = f b.1 := by
      by_contra h
      exact hne (hcl _ (e a.1).property _ (e b.1).property h x y (same hx hy) (same hx' hy'))
    exact Prod.ext (hinj hfc) ((mem_row.mp hx).symm.trans (by rw [hfc]; exact mem_row.mp hx'))
  have hR : Function.Injective R := by
    intro a b hab
    obtain ⟨x,y,hx,hy,hne⟩ := one_lt_card_iff.mp ((hr a).symm ▸ hj : 1 < (R a).card)
    exact strong hx hy (hab ▸ hx) (hab ▸ hy) hne
  let F := univ.image R
  refine ⟨F,?_,?_,?_,?_,⟨R,hR,rfl,?_⟩,?_⟩
  · simp [F,card_image_of_injective _ hR,Fintype.card_prod]
  · intro E hE
    obtain ⟨a,_,rfl⟩ := mem_image.mp hE
    exact hr _
  · intro E hE H hH hne
    obtain ⟨a,_,rfl⟩ := mem_image.mp hE
    obtain ⟨b,_,rfl⟩ := mem_image.mp hH
    refine card_le_one.mpr ?_
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_inter.mp hx
    obtain ⟨hy,hy'⟩ := mem_inter.mp hy
    exact by_contra fun h => hne (congrArg R (strong hx hy hx' hy' h))
  · intro x
    let g := fun c => R (c,(f c x).1)
    have hg : Function.Injective g := fun _ _ h => congrArg Prod.fst (hR h)
    have hf : F.filter (fun E => x ∈ E) = univ.image g := by
      ext E
      constructor
      · intro hE
        obtain ⟨hE,hx⟩ := mem_filter.mp hE
        obtain ⟨⟨c,i⟩,_,rfl⟩ := mem_image.mp hE
        have h : (f c x).1 = i := mem_row.mp hx
        exact mem_image.mpr ⟨c,mem_univ _,by simp only [g,h]⟩
      · intro hE
        obtain ⟨c,_,rfl⟩ := mem_image.mp hE
        exact mem_filter.mpr ⟨mem_image_of_mem R (mem_univ _),mem_row.mpr rfl⟩
    rw [hf,card_image_of_injective _ hg,card_univ,Fintype.card_fin]
  · intro c x
    exact ⟨(f c x).1,mem_row.mpr rfl,fun i hi => (mem_row.mp hi).symm⟩
  · intro D hd
    apply no_small_hit P ht hsv D
    intro p hp' i
    obtain ⟨c,hc⟩ := e.surjective ⟨p,hp'⟩
    have h : f c = p := congrArg Subtype.val hc
    exact hd _ (mem_image.mpr ⟨(c,i),mem_univ _,by dsimp only [R];rw [h]⟩)

end West
