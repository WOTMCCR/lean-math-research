module
public import SPick

@[expose] public section
namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


variable {n : ℕ} {A : Finset (Fin B.n)}

lemma bit_at (u : Fin n → B.Place) (v : Fin B.n ⊕ Fin B.t)
    (ht : ∀ i, tag (u i) = v) (hp : ∀ i, pos (u i) = i.val)
    (j : ℕ) (hj : j < n) :
    occ (pick A) u j = if j % 3 ≠ avoid (B:=B) A v then 1 else 0 := by
  simp [occ,hj,selected,ht,hp]

lemma bits (A : Finset (Fin B.n)) (u : Fin n → B.Place) (v : Fin B.n ⊕ Fin B.t)
    (ht : ∀ i, tag (u i) = v) (hp : ∀ i, pos (u i) = i.val)
    (k : ℕ) (hk : 3*k ≤ n) :
    score (occ (pick A) u) 0 (3*k) = 2*k := by
  apply exact_trios
  intro i hi
  rw [bit_at u v ht hp _ (by omega),bit_at u v ht hp _ (by omega),
    bit_at u v ht hp _ (by omega)]
  have ha : avoid (B:=B) A v < 3 := by
    cases v <;> simp [avoid]
    split <;> decide
  split_ifs <;> omega

lemma lscore_pick (A : Finset (Fin B.n)) (w : Fin B.n) :
    lscore (B:=B) (pick A) w = 4*B.K+1 + if w ∈ A then 1 else 0 := by
  have hl : B.L = 6*B.K+2 := rfl
  have hx := bits (B:=B) A (line w) (.inl w) (fun _ => rfl) (fun _ => rfl) (2*B.K) (by omega)
  have hr := bit_at (B:=B) (A:=A) (line w) (.inl w) (fun _ => rfl) (fun _ => rfl)
  unfold lscore
  conv => lhs; arg 3; rw [show B.L = 3*(2*B.K)+2 by omega]
  rw [concat,hx,zero_add,duo,hr _ (by omega),hr _ (by omega)]
  simp only [avoid]
  split_ifs <;> omega

lemma hscore_pick (A : Finset (Fin B.n)) (w : Fin B.t) :
    hscore (B:=B) (pick A) w = 4*B.R+2 := by
  have hl : B.H = 6*B.R+4 := rfl
  have hx := bits (B:=B) A (hoop w) (.inr w) (fun _ => rfl) (fun _ => rfl) (2*B.R+1) (by omega)
  have hr := bit_at (B:=B) (A:=A) (hoop w) (.inr w) (fun _ => rfl) (fun _ => rfl)
  unfold hscore
  conv => lhs; arg 3; rw [show B.H = 3*(2*B.R+1)+1 by omega]
  rw [concat,hx,zero_add]
  have he (f : ℕ → ℕ) (s : ℕ) : score f s 1 = f s := by simp [score]
  rw [he,hr _ (by omega)]
  have hy : 3*(2*B.R+1)%3=0 := by omega
  simp only [avoid,hy,ne_eq,not_true_eq_false,ite_false,add_zero]
  omega

lemma count_pick (A : Finset (Fin B.n)) :
    (pick (B:=B) A).card = B.load + A.card := by
  rw [split_count,load]
  simp only [lscore_pick,hscore_pick,line_total]
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  omega

lemma diss_exact (B : Board) : best B.core (B.load+B.alpha) := by
  refine ⟨fun _ hs => upper hs,?_⟩
  obtain ⟨A,ha,he⟩ := independent_max B
  exact ⟨_,picked_diss ha,(count_pick (B:=B) A).trans (by rw [he])⟩

end SG
