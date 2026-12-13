module
public import SWords
public import SLocal

@[expose] public section
namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


variable {n : ℕ} {S : Finset B.Place} {u : Fin n → B.Place}

def occ (S : Finset B.Place) (u : Fin n → B.Place) (i : ℕ) :=
  if h : i < n then if u ⟨i,h⟩ ∈ S then 1 else 0 else 0

lemma occ_le (S : Finset B.Place) (u : Fin n → B.Place) (i : ℕ) :
    occ S u i ≤ 1 := by
  unfold occ; split_ifs <;> decide

lemma occ_mem {i : ℕ} (h : i < n) :
    occ S u i = 1 ↔ u ⟨i,h⟩ ∈ S := by
  simp [occ,h]

lemma occ_sum (S : Finset B.Place) (u : Fin n → B.Place) :
    (∑ i, if u i ∈ S then 1 else 0 : ℕ) = score (occ S u) 0 n := by
  unfold score
  simp only [zero_add]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp [occ]

lemma no_triple (hd : diss B.core S) {i j k : ℕ}
    (hi : i < n) (hj : j < n) (hk : k < n)
    (he : internal (u ⟨i,hi⟩) (u ⟨j,hj⟩))
    (hf : internal (u ⟨j,hj⟩) (u ⟨k,hk⟩)) :
    occ S u i + occ S u j + occ S u k ≤ 2 := by
  have ha := occ_le S u i
  have hb := occ_le S u j
  have hc := occ_le S u k
  by_contra! h
  have hx := hd _ ((occ_mem (u:=u) (S:=S) hj).mp (by omega))
    _ ((occ_mem (u:=u) hi).mp (by omega)) _ ((occ_mem (u:=u) hk).mp (by omega))
    (adjacent.mpr (.inr (.inl he))) (adjacent.mpr (.inl (.inl hf)))
  rw [← hx] at hf
  exact step_no_reverse he hf

def line (u : Fin B.n) (i : Fin B.L) : B.Place := .inl (u,i)
def hoop (v : Fin B.t) (i : Fin B.H) : B.Place := .inr (v,i)

lemma line_ok (hd : diss B.core S) (v : Fin B.n) :
    valid (occ S (line v)) B.L := by
  refine ⟨occ_le S _,?_⟩
  intro i hi
  exact no_triple hd (by omega) (by omega) hi ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

lemma hoop_step (v : Fin B.t) {i : ℕ} (hi : i+1 < B.H) :
    internal (hoop (B:=B) v ⟨i,by omega⟩) (hoop v ⟨i+1,hi⟩) := by
  exact ⟨rfl,by simp [hoop,step,pos]; unfold H at hi;omega⟩

lemma hoop_back (v : Fin B.t) :
    internal (hoop (B:=B) v ⟨6*B.R+3,by unfold H;omega⟩)
      (hoop v ⟨0,by unfold H;omega⟩) := by
  exact ⟨rfl,by simp [hoop,step,pos,H]⟩

lemma hoop_score (hd : diss B.core S) (v : Fin B.t) :
    score (occ S (hoop v)) 0 B.H ≤ 4*B.R+2 := by
  have hh : B.H = 6*B.R+4 := rfl
  apply ring_high
  · refine ⟨occ_le S _,?_⟩
    intro i hi
    exact no_triple hd (by omega) (by omega) hi
      (hoop_step v (by omega)) (hoop_step v hi)
  · exact no_triple hd (by omega) (by omega) (by omega) (hoop_back v)
      (hoop_step v (by omega))
  · exact no_triple hd (by omega) (by omega) (by omega) (hoop_step v (by omega))
      (hoop_back v)

def lscore (S : Finset B.Place) (v : Fin B.n) := score (occ S (line v)) 0 B.L
def hscore (S : Finset B.Place) (v : Fin B.t) := score (occ S (hoop v)) 0 B.H

lemma split_count (S : Finset B.Place) :
    S.card = ∑ v, lscore S v + ∑ v, hscore S v := by
  calc
    _ = (∑ x, if x ∈ S then 1 else 0 : ℕ) := by simp
    _ = _ := by
      rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
      unfold lscore hscore
      simp_rw [← occ_sum]
      rfl

end SG
