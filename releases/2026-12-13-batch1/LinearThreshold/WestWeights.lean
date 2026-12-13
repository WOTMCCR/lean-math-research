module
public import WestOrbit

@[expose] public section
namespace West
open Finset
set_option linter.unusedSectionVars false
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local notation "V" => I × J
local notation "Perm" => Equiv.Perm V


def fiber (D : Finset V) (i : I) := univ.filter (fun j : J => (i,j) ∈ D)

@[simp] theorem mem_fiber {D : Finset V} {i : I} {j : J} :
    j ∈ fiber D i ↔ (i,j) ∈ D := by simp [fiber]

theorem fiber_inj : Function.Injective (fiber (I := I) (J := J)) := by
  intro D E h
  ext ⟨i,j⟩
  rw [← mem_fiber,← mem_fiber,h]

theorem fiber_sum (D : Finset V) : (∑ i, (fiber D i).card) = D.card := by
  have hh := Fintype.sum_prod_type (fun x : I × J => if x ∈ D then (1 : ℕ) else 0)
  simp only [fiber,card_filter]
  rw [← hh, sum_boole]
  simp

theorem fiber_sub (D : Finset V) :
    (∑ i, (Fintype.card J - (fiber D i).card)) = Fintype.card V - D.card := by
  have h : (∑ i, (Fintype.card J - (fiber D i).card)) + D.card = Fintype.card V := by
    conv_lhs => rhs; rw [← fiber_sum D]
    rw [← sum_add_distrib,Fintype.card_prod,← card_univ (α := I)]
    exact sum_const_nat fun i _ => Nat.sub_add_cancel (card_le_univ _)
  omega

def good (I J : Type) [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (t : ℕ) :=
  (family (I × J) t).filter fun D => ∀ i, (fiber D i).Nonempty

theorem good_sub (t : ℕ) : good I J t ⊆ family V t := filter_subset _ _

def wt (a b : ℕ) (Y : Finset J) := if Y = ∅ then 0 else a^Y.card * b^(Fintype.card J - Y.card)

theorem wt_sum (a b : ℕ) :
    (∑ Y : Finset J, wt a b Y) = (a+b)^Fintype.card J - b^Fintype.card J := by
  let f := fun Y : Finset J => a^Y.card * b^(Fintype.card J - Y.card)
  have hsum : (∑ Y, f Y) = (a+b)^Fintype.card J := by
    simpa only [f,powerset_univ,card_univ] using sum_pow_mul_eq_add_pow a b (univ : Finset J)
  have h : (∑ Y : Finset J, wt a b Y) + b^Fintype.card J = ∑ Y, f Y := by
    have e := sum_erase_add (univ : Finset (Finset J)) (wt a b) (mem_univ ∅)
    rw [← e]
    rw [← sum_erase_add (univ : Finset (Finset J)) f (mem_univ ∅)]
    have ez : wt a b (∅ : Finset J) = 0 := by simp [wt]
    have ef : f ∅ = b^Fintype.card J := by simp [f]
    rw [ez,add_zero,ef]
    exact congrArg (· + b ^ Fintype.card J) (sum_congr rfl fun Y hY =>
      ite_eq_right (mem_erase.mp hY).1)
  rw [hsum] at h
  omega

theorem wt_bound (t a b : ℕ) : (good I J t).card * (a^t * b^(Fintype.card V-t)) ≤
    ((a+b)^Fintype.card J - b^Fintype.card J)^Fintype.card I := by
  let w := fun f : I → Finset J => ∏ i, wt a b (f i)
  have hc : ∀ D ∈ good I J t, w (fiber D) = a^t * b^(Fintype.card V-t) := by
    intro D hD
    obtain ⟨hd,hne⟩ := mem_filter.mp hD
    have eq := mem_family.mp hd
    dsimp only [w]
    calc
      _ = ∏ i, (a^(fiber D i).card * b^(Fintype.card J - (fiber D i).card)) := by
        exact prod_congr rfl fun i _ => ite_eq_right (hne i).ne_empty
      _ = _ := by
        rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum,fiber_sum,fiber_sub,eq]
  calc
    _ = ∑ D ∈ good I J t, w (fiber D) := (sum_const_nat hc).symm
    _ = ∑ f ∈ (good I J t).image fiber, w f := (sum_image fiber_inj.injOn).symm
    _ ≤ ∑ f, w f := sum_le_sum_of_subset (subset_univ _)
    _ = ∏ _i : I, ∑ Y : Finset J, wt a b Y :=
      (Fintype.prod_sum (fun (_i : I) (Y : Finset J) => wt a b Y)).symm
    _ = _ := by simp only [wt_sum,prod_const,card_univ]

end West
