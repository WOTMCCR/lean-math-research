module
public import PairCount
@[expose] public section

/-! A sensor owns a clique and several independent pairs of satellites.
Blocks occupy consecutive rank intervals in order of nondecreasing size. -/
noncomputable section
open Finset SimpleGraph
namespace TriangleSpectrum

structure Layout where
  I : Type
  [fin : Fintype I]
  [dec : DecidableEq I]
  inhabited : Nonempty I
  a : I → ℕ
  b : I → ℕ
  bmin : ∀ i, 2 ≤ b i
  small : ∀ i, b i < a i
  fits : ∀ i, a i ≤ 4 * Fintype.card I
  unique : ∀ i j, a i = a j → b i = b j → i = j

attribute [instance] Layout.fin Layout.dec

namespace Layout

variable (L : Layout)

abbrev Block := Σ i : L.I, Option (Fin (L.b i))

def size (B : L.Block) : ℕ := match B.2 with
  | none => L.a B.1
  | some _ => 2

abbrev Sat := Σ B : L.Block, Fin (L.size B)

def M : ℕ := Fintype.card L.Sat

abbrev Core := Fin (L.M+1)
abbrev V := L.I ⊕ L.Sat ⊕ L.Core

lemma a_min (i : L.I) : 3 ≤ L.a i := lt_of_le_of_lt (L.bmin i) (L.small i)

lemma size_min (B : L.Block) : 2 ≤ L.size B := by
  obtain ⟨i,_ | j⟩ := B
  · exact le_trans (by decide : 2 ≤ 3) (L.a_min i)
  · exact le_rfl

lemma size_none (i : L.I) : L.size ⟨i,none⟩ = L.a i := rfl

lemma size_some (i : L.I) (j : Fin (L.b i)) : L.size ⟨i,some j⟩ = 2 := rfl

lemma mass_blocks : L.M = ∑ B : L.Block, L.size B := by
  unfold M Sat
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]

lemma mass_formula : L.M = ∑ i : L.I, (L.a i + 2 * L.b i) := by
  rw [mass_blocks]
  unfold Block
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_option]
  simp [size_none, size_some, mul_comm]

lemma order_formula : Fintype.card L.V = Fintype.card L.I + 2 * L.M + 1 := by
  unfold V Core
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin]
  unfold M
  omega

lemma mass_lower : 4 * Fintype.card L.I < L.M := by
  rw [mass_formula]
  have h := sum_le_sum (s := (univ : Finset L.I)) (f := fun _ => (7 : ℕ))
    (g := fun i => L.a i + 2 * L.b i) (by
      intro i _
      have := L.bmin i
      have := L.a_min i
      omega)
  rw [sum_const, card_univ, smul_eq_mul] at h
  let _ := L.inhabited
  have := Fintype.card_pos (α := L.I)
  omega

lemma size_lt (B : L.Block) : L.size B < L.M := by
  obtain ⟨i,_ | j⟩ := B
  · exact lt_of_le_of_lt (L.fits i) L.mass_lower
  · exact lt_of_le_of_lt (le_trans (by decide : 2 ≤ 3) (L.a_min i))
      (lt_of_le_of_lt (L.fits i) L.mass_lower)

def key (B : L.Block) : ℕ :=
  L.size B * Fintype.card L.Block + (Fintype.equivFin L.Block B).val

lemma key_lt_of_size {B C : L.Block} (h : L.size B < L.size C) :
    L.key B < L.key C := by
  have h₁ := Nat.mul_le_mul_right (Fintype.card L.Block) h
  change (L.size B + 1) * Fintype.card L.Block ≤ _ at h₁
  rw [Nat.add_mul,one_mul] at h₁
  have h₂ := (Fintype.equivFin L.Block B).isLt
  unfold key
  omega

lemma size_mono {B C : L.Block} (h : L.key B ≤ L.key C) :
    L.size B ≤ L.size C :=
  le_of_not_gt fun h' => (not_lt_of_ge h) (L.key_lt_of_size h')

lemma key_inj : Function.Injective L.key := by
  intro B C h
  have hs := le_antisymm (L.size_mono h.le) (L.size_mono h.ge)
  unfold key at h
  rw [hs] at h
  exact (Fintype.equivFin L.Block).injective (Fin.ext (Nat.add_left_cancel h))

def start (B : L.Block) : ℕ :=
  ∑ A ∈ univ.filter (fun A => L.key A < L.key B), L.size A

def finish (B : L.Block) : ℕ := L.start B + L.size B

def rank (x : L.Sat) : ℕ := L.start x.1 + x.2.val

lemma finish_sum (B : L.Block) :
    L.finish B = ∑ A ∈ univ.filter (fun A => L.key A ≤ L.key B), L.size A := by
  have hp : univ.filter (fun A => L.key A ≤ L.key B) =
      insert B (univ.filter (fun A => L.key A < L.key B)) := by
    ext A
    simp only [mem_filter, mem_univ,true_and,mem_insert]
    rw [le_iff_lt_or_eq, L.key_inj.eq_iff, or_comm]
  rw [hp,sum_insert (by simp), add_comm]
  rfl

lemma separated {B C : L.Block} (h : L.key B < L.key C) :
    L.finish B ≤ L.start C := by
  rw [finish_sum]
  apply sum_le_sum_of_subset
  intro A hA
  exact mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt (mem_filter.mp hA).2 h⟩

lemma finish_le (B : L.Block) : L.finish B ≤ L.M := by
  rw [finish_sum,mass_blocks]
  exact sum_le_sum_of_subset (filter_subset _ _)

lemma rank_lt (x : L.Sat) : L.rank x < L.finish x.1 :=
  Nat.add_lt_add_left x.2.isLt _

lemma start_le (x : L.Sat) : L.start x.1 ≤ L.rank x := Nat.le_add_right _ _

lemma rank_bound (x : L.Sat) : L.rank x < L.M := lt_of_lt_of_le (L.rank_lt x) (L.finish_le _)

lemma key_of_le {x y : L.Sat} (h : L.rank x ≤ L.rank y) : L.key x.1 ≤ L.key y.1 := by
  by_contra! h'
  have := L.separated h'
  have := L.rank_lt y
  have := L.start_le x
  omega

lemma rank_inj : Function.Injective L.rank := by
  rintro ⟨B,x⟩ ⟨C,y⟩ h
  have he : B = C := L.key_inj
    (le_antisymm (L.key_of_le h.le) (L.key_of_le h.ge))
  subst C
  have hxy : x = y := Fin.ext (Nat.add_left_cancel h)
  rw [hxy]

lemma rank_exists {k : ℕ} (hk : k < L.M) : ∃ x : L.Sat, L.rank x = k := by
  let f : L.Sat → Fin L.M := fun x => ⟨L.rank x, L.rank_bound x⟩
  have hb : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun _ _ he => L.rank_inj (congrArg Fin.val he), by rw [Fintype.card_fin]; rfl⟩
  obtain ⟨x,hx⟩ := hb.2 ⟨k,hk⟩
  exact ⟨x,congrArg Fin.val hx⟩

lemma large_start (i : L.I) :
    4 * Fintype.card L.I ≤ L.start ⟨i,none⟩ := by
  unfold start
  rw [sum_filter]
  unfold Block
  rw [Fintype.sum_sigma]
  have h : (4 : ℕ) * Fintype.card L.I = ∑ _ : L.I, (4 : ℕ) := by simp [mul_comm]
  rw [h]
  apply sum_le_sum
  intro j _
  rw [Fintype.sum_option]
  apply le_add_left
  have he (x : Fin (L.b j)) : L.key ⟨j,some x⟩ < L.key ⟨i,none⟩ :=
    L.key_lt_of_size (show 2 < L.a i from L.a_min i)
  simp only [he,ite_true,size_some,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  have := L.bmin j
  omega

end Layout
end TriangleSpectrum
