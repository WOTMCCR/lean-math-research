module
public import SScores

@[expose] public section
namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


variable {S : Finset B.Place}

def fulls (S : Finset B.Place) := univ.filter fun v => lscore S v = 4*B.K+2

lemma filled (hd : diss B.core S) {v : Fin B.n} (hv : v ∈ fulls S)
    (j : Fin B.L) (hj : j.val % 3 = 1) :
    line v j ∈ S ∧ ∃ x ∈ S, internal x (line v j) := by
  have hl : B.L = 6*B.K+2 := rfl
  let i := j.val/3
  have hi : i ≤ 2*B.K := by unfold i; omega
  have he : j.val = 3*i+1 := by unfold i; omega
  have h := path_port (line_ok hd v) ((mem_filter.mp hv).2) hi
  have h₀ : 3*i < B.L := by omega
  have h₁ : 3*i+1 < B.L := by omega
  have hj' : j = ⟨_,h₁⟩ := Fin.ext he
  rw [hj']
  exact ⟨(occ_mem h₁).mp h.2,_,(occ_mem h₀).mp h.1,rfl,rfl⟩

lemma saturated (hd : diss B.core S) : B.alone (fulls S) := by
  intro e hu hv
  obtain ⟨hu',x,hx,he⟩ := filled hd hu (rightSlot e) (by simp only [rightSlot];omega)
  have hv' := (filled hd hv (leftSlot e) (by simp only [leftSlot];omega)).1
  have h := hd _ hu' _ hx _ hv' (adjacent.mpr (.inr (.inl he)))
    (adjacent.mpr (.inl (.inr ⟨.inl e,rfl,rfl⟩)))
  apply separate (d := Sum.inl e) (B := B)
  rw [h] at he
  exact he.1.symm

lemma independent_bound {A : Finset (Fin B.n)} (ha : B.alone A) : A.card ≤ B.alpha :=
  le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),ha⟩)

lemma independent_max (B : Board) : ∃ A, B.alone A ∧ A.card = B.alpha := by
  have hh : (univ.powerset.filter B.alone).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [alone]⟩⟩
  obtain ⟨A,hA,he⟩ := exists_mem_eq_sup _ hh Finset.card
  exact ⟨A,(mem_filter.mp hA).2,he.symm⟩

lemma line_total (B : Board) (A : Finset (Fin B.n)) :
    (∑ v, ((4*B.K+1) + if v ∈ A then 1 else 0)) = B.n*(4*B.K+1)+A.card := by
  rw [sum_add_distrib]
  simp

lemma upper (hd : diss B.core S) : S.card ≤ B.load+B.alpha := by
  have ls (v : Fin B.n) : lscore S v ≤ (4*B.K+1) + if v ∈ fulls S then 1 else 0 := by
    have hh : lscore S v ≤ 4*B.K+2 := path_high (line_ok hd v)
    split
    · omega
    · rename_i h
      simp only [fulls,mem_filter,mem_univ,true_and] at h
      omega
  have l := sum_le_sum (s := univ) (fun v _ => ls v)
  rw [line_total] at l
  have h : (∑ v, hscore S v) ≤ B.t*(4*B.R+2) := by
    calc
      _ ≤ ∑ _ : Fin B.t, (4*B.R+2) := sum_le_sum fun v _ => hoop_score hd v
      _ = _ := by simp
  have hh := independent_bound (saturated hd)
  rw [split_count,load]
  omega

end SG
