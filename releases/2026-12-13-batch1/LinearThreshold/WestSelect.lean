module
public import WestWeights

@[expose] public section
namespace West
open Finset
set_option linter.unusedSectionVars false
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "V" => I × J
local notation "Perm" => Equiv.Perm V


def agreeOnly (p q : Perm) : Prop := ∀ x y : V,
    (p x).1 = (p y).1 → (q x).1 = (q y).1 → x = y

def clear (P : Finset Perm) : Prop := ∀ p ∈ P, ∀ q ∈ P, p ≠ q → agreeOnly p q

theorem legal_agree {P : Finset Perm} {p : Perm} (hp : p ∈ near P 0) {q : Perm}
    (hq : q ∈ P) : agreeOnly p q := by
  intro x y h₁ h₂
  by_contra h
  have hbad : (x,y) ∈ bad P p :=
    mem_bad.mpr ⟨mem_neighbors.mpr ⟨Ne.symm h,q,hq,h₂.symm⟩,h₁⟩
  exact (not_lt.mpr (mem_near.mp hp)) (card_pos.mpr ⟨_,hbad⟩)

theorem legal_fresh {P : Finset Perm} {p : Perm} (hp : p ∈ near P 0)
    (hn : 0 < Fintype.card V) (hk : 1 < Fintype.card J) : p ∉ P := by
  intro h
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp hn
  obtain ⟨x,y,hx,hy,hne⟩ :=
    one_lt_card_iff.mp (show 1 < (row p v.1).card by rw [row_card]; exact hk)
  have he := (mem_row.mp hx).trans (mem_row.mp hy).symm
  exact hne (legal_agree hp h x y he he)

theorem legal_insert {P : Finset Perm} {p : Perm} (hp : p ∈ near P 0) (hP : clear P) :
    clear (insert p P) := by
  intro q hq0 r hr0 hne x y h₁ h₂
  rcases mem_insert.mp hq0 with rfl|hq
  · have hr' := (mem_insert.mp hr0).resolve_left hne.symm
    exact legal_agree hp hr' x y h₁ h₂
  · rcases mem_insert.mp hr0 with rfl|hr
    · exact legal_agree hp hq x y h₂ h₁
    · exact hP _ hq _ hr hne x y h₁ h₂

def survivors (t : ℕ) (P : Finset Perm) :=
  (family V t).filter (fun D => ∀ p : Perm, p ∈ P → D.image p ∈ good I J t)

theorem surv_sub (t : ℕ) (P : Finset Perm) : survivors t P ⊆ family V t := filter_subset _ _

theorem surv_insert (t : ℕ) (P : Finset Perm) (p : Perm) :
    survivors t (insert p P) = retained (good I J t) (survivors t P) p := by
  ext D
  simp only [survivors,retained,mem_filter,forall_mem_insert]
  simp only [and_left_comm,and_comm]

theorem select_classes (d t K : ℕ) (hk₀ : 0 < K)
    (hk : 2 * Fintype.card J * (d * Fintype.card J) ≤ K)
    (hn : K < Fintype.card V) (hj : 1 < Fintype.card J) :
    ∃ P : Finset Perm, P.card = d ∧ clear P ∧
      (family V t).card ^ d * (survivors t P).card ≤
        (loss (Fintype.card V) K * (good I J t).card)^d * (family V t).card := by
  induction d with
  | zero =>
    refine ⟨∅,rfl,by simp [clear],?_⟩
    simpa using card_le_card (surv_sub t (∅ : Finset Perm))
  | succ d ih =>
    have h' : 2 * Fintype.card J * (d * Fintype.card J) ≤ K :=
      le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ d))) hk
    obtain ⟨P,hP,hcl,h⟩ := ih h'
    have hl := legal_fraction P hk₀ (by rw [hP]; exact h') hn
    obtain ⟨p,hp,hret⟩ := choose_perm _ _ (good_sub t) (surv_sub t P) _ hl
    refine ⟨insert p P,?_,legal_insert hp hcl,?_⟩
    · rw [card_insert_of_notMem (legal_fresh hp (by omega) hj),hP]
    rw [surv_insert, pow_succ, mul_assoc, pow_succ', mul_assoc]
    apply le_trans (Nat.mul_le_mul_left _ hret)
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ h

theorem select_none (d t K : ℕ) (hk₀ : 0 < K)
    (hk : 2 * Fintype.card J * ((d+1) * Fintype.card J) ≤ K)
    (hn : K < Fintype.card V) (hj : 1 < Fintype.card J)
    (hnum : (loss (Fintype.card V) K * (good I J t).card)^(d+1) <
      ((Fintype.card V).choose t)^d) :
    ∃ P : Finset Perm, P.card = d+1 ∧ clear P ∧ survivors t P = ∅ := by
  obtain ⟨P,hP,hcl,h⟩ := select_classes _ t K hk₀ hk hn hj
  refine ⟨P,hP,hcl,?_⟩
  by_contra he
  have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  have hc := lt_of_lt_of_le hpos (card_le_card (surv_sub t P))
  rw [← family_card] at hnum
  have hlt := lt_of_le_of_lt h (Nat.mul_lt_mul_of_pos_right hnum hc)
  rw [pow_succ] at hlt
  exact (not_le.mpr hlt) (Nat.le_mul_of_pos_right _ hpos)

end West
