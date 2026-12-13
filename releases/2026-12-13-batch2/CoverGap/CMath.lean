module
public import CLocal

@[expose] public section

namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


lemma row {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    G.degree x = ∑ y, if G.Adj x y then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree,sum_boole,Nat.cast_id]
  congr 1
  ext
  simp

lemma row_le {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p]
    (h : ∀ y z, p y → p z → y = z) :
    (∑ y, if p y then 1 else 0 : ℕ) ≤ 1 := by
  rw [sum_boole,Nat.cast_id]
  exact card_le_one.mpr fun y hy z hz => h y z (mem_filter.mp hy).2 (mem_filter.mp hz).2

lemma row_iff {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p]
    (h : ∀ y z, p y → p z → y = z) :
    (∑ y, if p y then 1 else 0 : ℕ) = if ∃ y, p y then 1 else 0 := by
  have hu := row_le p h
  rw [sum_boole,Nat.cast_id] at hu ⊢
  split
  next hx =>
    obtain ⟨x,hx⟩ := hx
    have hl : 0 < (univ.filter p).card :=
      card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
    exact Nat.le_antisymm hu hl
  next hx =>
    rw [card_eq_zero]
    ext y
    simp only [mem_filter,mem_univ,true_and,notMem_empty,iff_false]
    exact fun hy => hx ⟨y,hy⟩

lemma link_unique (x y z : B.Place) (h : external x y ∨ external y x)
    (g : external x z ∨ external z x) : y = z := by
  rcases h with ⟨d,rfl,rfl⟩|⟨d,rfl,rfl⟩ <;> rcases g with ⟨e,h₁,h₂⟩|⟨e,h₁,h₂⟩
  · rw [start_inj _ h₁] at h₂; exact h₂
  · exact False.elim (start_end h₂.symm)
  · exact False.elim (start_end h₁)
  · rw [finish_inj _ h₂] at h₁; exact h₁

instance (B : Board) : DecidableRel (@internal B) := by
  intro x y; unfold internal; infer_instance

instance (B : Board) : DecidableRel (@external B) := by
  intro x y; unfold external; infer_instance

def fwd (x : B.Place) : ℕ := ∑ y, if internal x y then 1 else 0
def back (x : B.Place) : ℕ := ∑ y, if internal y x then 1 else 0
def cross (x : B.Place) : ℕ := ∑ y, if external x y then 1 else 0
def revcross (x : B.Place) : ℕ := ∑ y, if external y x then 1 else 0

lemma partition_at (x : B.Place) :
    B.core.degree x = fwd x + back x + (cross x + revcross x) := by
  rw [row,fwd,back,cross,revcross,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have h₁ := @inside_out B x y
  have h₂ := @inside_out B y x
  have h₃ := @reverse_forbidden B x y
  unfold arc at h₃
  have h₄ := @adjacent B x y
  unfold arc at h₄
  split_ifs <;> first | rfl | tauto

lemma subcubic (x : B.Place) : B.core.degree x ≤ 3 := by
  have h₁ : fwd x ≤ 1 := row_le _ (fun _ _ => next_unique)
  have h₂ : back x ≤ 1 := row_le (fun y => internal y x) (fun _ _ => prev_unique)
  have h₃ := row_le _ (link_unique x)
  have h₄ : cross x + revcross x =
      ∑ y, if external x y ∨ external y x then 1 else 0 := by
    rw [cross,revcross,← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    by_cases a : external x y
    · have b : ¬external y x := fun g => reverse_forbidden (Or.inr a) (Or.inr g)
      simp [a,b]
    · simp [a]
  rw [partition_at,h₄]
  omega

end SG

namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


lemma path_out (u : Fin B.n) (i : Fin B.L) :
    fwd (B := B) (.inl (u,i)) = if i.val + 1 < B.L then 1 else 0 := by
  rw [fwd,row_iff _ (fun _ _ => next_unique)]
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨(⟨v,k⟩|⟨v,k⟩),ht,hp⟩
    · simp only [step,pos] at hp
      omega
    · simp [tag] at ht
  · exact fun h => ⟨.inl (u,⟨_,h⟩),rfl,rfl⟩

lemma ring_out (u : Fin B.t) (i : Fin B.H) :
    fwd (B := B) (.inr (u,i)) = 1 := by
  rw [fwd,row_iff _ (fun _ _ => next_unique)]
  refine ite_eq_left_iff.mpr (fun hn => False.elim (hn ?_))
  have hp : step (B := B) (.inr (u,i)) < B.H := by
    simp only [step,H]; split <;> omega
  exact ⟨.inr (u,⟨_,hp⟩),rfl,rfl⟩

lemma forward (B : Board) : ∑ x : B.Place, fwd x =
    B.n*(6*B.K+1) + B.t*B.H := by
  have hp : (∑ i : Fin B.L, if i.val+1 < B.L then 1 else 0 : ℕ) = 6*B.K+1 := by
    let z : Fin B.L := ⟨6*B.K+1,by unfold L;omega⟩
    rw [sum_boole,Nat.cast_id]
    have ht : (univ.filter fun i : Fin B.L => i.val + 1 < B.L) = univ.erase z := by
      ext i
      simp [Fin.ext_iff,z,L]
      omega
    rw [ht,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    unfold L
    omega
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type]
  simp only [path_out,hp,ring_out]
  simp

lemma crossed (B : Board) : ∑ x : B.Place, cross x = B.m+B.t := by
  have hc (x : B.Place) : cross x = if x ∈ univ.image (@start B) then 1 else 0 := by
    rw [cross,row_iff _ (fun a b ha hb => link_unique _ _ _ (Or.inl ha) (Or.inl hb))]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨y,d,h,_⟩
      exact mem_image.mpr ⟨d,mem_univ _,h⟩
    · intro hx
      obtain ⟨d,_,hd⟩ := mem_image.mp hx
      exact ⟨_,d,hd,rfl⟩
  simp_rw [hc]
  rw [sum_boole,Nat.cast_id]
  have hh : univ.filter (fun x => x ∈ univ.image (@start B)) = univ.image (@start B) := by
    ext
    simp
  rw [hh,card_image_of_injective _ (start_inj _),card_univ]
  simp [Link]

lemma card_order (B : Board) : Fintype.card B.Place = B.order := by
  simp [Place,order]

lemma card_size (B : Board) : B.core.edgeFinset.card = B.size := by
  have h₁ : (∑ x : B.Place, back x) = ∑ x : B.Place, fwd x := by
    unfold back fwd
    rw [sum_comm]
  have h₂ : (∑ x : B.Place, revcross x) = ∑ x : B.Place, cross x := by
    unfold revcross cross
    rw [sum_comm]
  have he := B.core.sum_degrees_eq_twice_card_edges
  simp only [partition_at,sum_add_distrib,h₁,h₂,forward,crossed] at he
  unfold size
  rw [Nat.mul_add B.t B.H,Nat.mul_one]
  omega

end SG

namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


def valid (f : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ i, f i ≤ 1) ∧ (∀ i, i+2 < n → f i + f (i+1) + f (i+2) ≤ 2)

def score (f : ℕ → ℕ) (s k : ℕ) := ∑ i ∈ range k, f (s+i)

variable {f : ℕ → ℕ} {n s k : ℕ}

lemma concat (f : ℕ → ℕ) (s k l : ℕ) :
    score f s (k+l) = score f s k + score f (s+k) l := by
  unfold score
  rw [sum_range_add]
  simp only [Nat.add_assoc]

lemma trio (f : ℕ → ℕ) (s : ℕ) :
    score f s 3 = f s + f (s+1) + f (s+2) := by
  simp [score,sum_range_succ]

lemma duo (f : ℕ → ℕ) (s : ℕ) :
    score f s 2 = f s + f (s+1) := by
  simp [score,sum_range_succ]

lemma cap (h : valid f n) (hs : s+3*k ≤ n) :
    score f s (3*k) ≤ 2*k := by
  induction k with
  | zero => simp [score]
  | succ k ih =>
    rw [Nat.mul_succ,concat,trio]
    have hu := h.2 (s+3*k) (by omega)
    have := ih (by omega)
    omega

lemma exact_trios
    (h : ∀ i, i < k → f (3*i)+f (3*i+1)+f (3*i+2) = 2) :
    score f 0 (3*k) = 2*k := by
  induction k with
  | zero => simp [score]
  | succ k ih =>
    rw [Nat.mul_succ,concat,trio, zero_add,h k (by omega),ih (fun i hi => h i (by omega))]
    omega

lemma path_split (h : valid f (6*k+2)) {i : ℕ} (hi : i ≤ 2*k) :
    score f 0 (6*k+2) ≤ 4*k + f (3*i) + f (3*i+1) := by
  have ht := cap (s := 0) (k := i) h (by omega)
  have hu := cap (s := 3*i+2) (k := 2*k-i) h (by omega)
  rw [show 6*k+2 = 3*i+(2+3*(2*k-i)) by omega,concat,zero_add,concat,duo]
  omega

lemma path_high (h : valid f (6*k+2)) : score f 0 (6*k+2) ≤ 4*k+2 := by
  have := path_split (i:=0) h (by omega)
  have u := h.1 0
  have v := h.1 1
  simp only [Nat.mul_zero,zero_add] at this
  omega

lemma path_port (h : valid f (6*k+2)) (he : score f 0 (6*k+2) = 4*k+2)
    {i : ℕ} (hi : i ≤ 2*k) : f (3*i) = 1 ∧ f (3*i+1) = 1 := by
  have := path_split h hi
  have u := h.1 (3*i)
  have v := h.1 (3*i+1)
  omega

lemma ring_high (h : valid f (6*k+4))
    (h₀ : f (6*k+3)+f 0+f 1 ≤ 2) (hl : f (6*k+2)+f (6*k+3)+f 0 ≤ 2) :
    score f 0 (6*k+4) ≤ 4*k+2 := by
  by_contra! he
  have hc := cap (s:=0) (k:=2*k+1) h (by omega)
  have hd := cap (s:=1) (k:=2*k+1) h (by omega)
  have ha : score f 0 (6*k+4) = score f 0 (3*(2*k+1)) + f (6*k+3) := by
    rw [show 6*k+4 = 3*(2*k+1)+1 by omega,concat]
    simp [score,show 3*(2*k+1) = 6*k+3 by omega]
  have hb : score f 0 (6*k+4) = f 0 + score f 1 (3*(2*k+1)) := by
    rw [show 6*k+4 = 1+3*(2*k+1) by omega,concat]
    simp [score]
  have hu := h.1 0
  have hv := h.1 (6*k+3)
  have hm := cap (s:=2) (k:=2*k) h (by omega)
  have ht : score f 0 (6*k+4) =
      f 0 + f 1 + (score f 2 (3*(2*k)) + (f (6*k+2) + f (6*k+3))) := by
    rw [show 6*k+4 = 2+(3*(2*k)+2) by omega,concat,zero_add,concat,duo,duo]
    rw [show 2+3*(2*k) = 6*k+2 by omega]
  omega

end SG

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

namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


variable {A : Finset (Fin B.n)} {x y z : B.Place}

def avoid (A : Finset (Fin B.n)) : Fin B.n ⊕ Fin B.t → ℕ
  | .inl v => if v ∈ A then 2 else 1
  | .inr _ => 0

def pick (A : Finset (Fin B.n)) : Finset B.Place :=
  univ.filter fun x => pos x % 3 ≠ avoid (B:=B) A (tag x)

lemma selected : x ∈ pick A ↔ pos x % 3 ≠ avoid (B:=B) A (tag x) := by
  simp [pick]

lemma isolated (ha : B.alone A) (hx : x ∈ pick A) (hy : y ∈ pick A)
    (he : external x y) : False := by
  obtain ⟨d,rfl,rfl⟩ := he
  rw [selected] at hx hy
  cases d with
  | inl j =>
    simp only [start,finish,tag,pos,rightSlot,leftSlot,avoid] at hx hy
    have hu : B.u j ∈ A := by split at hx <;> first | assumption | omega
    have hv : B.v j ∈ A := by split at hy <;> first | assumption | omega
    exact ha j hu hv
  | inr j =>
    simp [finish,tag,pos,avoid] at hy

lemma linear_step (hx : x ∈ pick A) (he : internal x y) : pos x + 1 = pos y := by
  have hh := he.2
  rw [selected] at hx
  rcases x with ⟨v,i⟩|⟨v,i⟩
  · exact hh
  · simp only [tag,pos,step,avoid,H] at hx hh ⊢
    split at hh <;> omega

lemma selected_chain (hx : x ∈ pick A) (hy : y ∈ pick A) (hz : z ∈ pick A)
    (h : internal x y) (g : internal y z) : False := by
  have he := linear_step hx h
  have hf := linear_step hy g
  rw [selected,h.1] at hx
  rw [selected] at hy
  rw [selected,← g.1] at hz
  have ha : avoid (B:=B) A (tag y) < 3 := by
    cases tag y <;> simp [avoid]
    split <;> decide
  omega

lemma picked_diss (ha : B.alone A) : diss B.core (pick A) := by
  intro x hx y hy z hz he hf
  have hh (w : B.Place) (hw : w ∈ pick A) (e : B.core.Adj x w) :
      internal x w ∨ internal w x := by
    rcases adjacent.mp e with (a|a)|(a|a)
    · exact Or.inl a
    · exact (isolated ha hx hw a).elim
    · exact Or.inr a
    · exact (isolated ha hw hx a).elim
  rcases hh y hy he with e|e <;> rcases hh z hz hf with f|f
  · exact next_unique e f
  · exact (selected_chain hz hx hy f e).elim
  · exact (selected_chain hy hx hz e f).elim
  · exact prev_unique e f

end SG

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

namespace SG
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj]

omit [DecidableEq V] in
lemma tot_leaves (h : ∀ v, J.degree v ≤ 3) :
    Fintype.card (Fringe J) + 2*J.edgeFinset.card = 3*Fintype.card V := by
  rw [← J.sum_degrees_eq_twice_card_edges,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [← sum_add_distrib]
  simp [Nat.sub_add_cancel (h _),Nat.mul_comm]

lemma deg_core (h : ∀ v, J.degree v ≤ 3) (x : V) :
    (complete J).degree (.inl x) = 3 := by
  rw [row,Fintype.sum_sum_type,Fintype.sum_sigma]
  have hl : (∑ y : V, if (complete J).Adj (.inl x) (.inl y) then 1 else 0 : ℕ) =
      J.degree x := by rw [row]; rfl
  rw [hl]
  have hs : (∑ v : V, ∑ i : Fin (3-J.degree v),
      if (complete J).Adj (.inl x) (.inr ⟨v,i⟩) then 1 else 0 : ℕ) = 3-J.degree x := by
    rw [sum_eq_single x]
    · simp [complete,tied]
    · intro v _ hv
      simp [complete,tied,Ne.symm hv]
    · simp
  rw [hs]
  exact Nat.add_sub_of_le (h _)

lemma deg_tip (x : Fringe J) : (complete J).degree (.inr x) = 1 := by
  rw [row,Fintype.sum_sum_type]
  simp [complete,tied]
  rw [sum_eq_single x.1]
  · simp
  · intro y _ hy; simp [Ne.symm hy]
  · simp

lemma cubes (h : ∀ v, J.degree v ≤ 3) (x : Full J) :
    (complete J).degree x = 1 ∨ (complete J).degree x = 3 := by
  cases x with
  | inl x => exact Or.inr (deg_core h x)
  | inr x => exact Or.inl (deg_tip x)

lemma m_complete (h : ∀ v, J.degree v ≤ 3) :
    (complete J).edgeFinset.card = Fintype.card (Fringe J) + J.edgeFinset.card := by
  have hh := (complete J).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at hh
  simp only [deg_core h,deg_tip,sum_const,card_univ,smul_eq_mul,mul_one] at hh
  have hl := tot_leaves h
  rw [Nat.mul_comm (Fintype.card V) 3] at hh
  omega

lemma light (h : ∀ v, J.degree v ≤ 3) :
    (univ.filter fun x => (complete J).degree x = 1).card = Fintype.card (Fringe J) := by
  symm
  have hh := sum_boole (R:=ℕ) (fun v => (complete J).degree v = 1) univ
  rw [Nat.cast_id,Fintype.sum_sum_type] at hh
  rw [← hh]
  simp [deg_core h,deg_tip]

lemma heavy (h : ∀ v, J.degree v ≤ 3) :
    (univ.filter fun x => (complete J).degree x = 3).card = Fintype.card V := by
  symm
  have hh := sum_boole (R:=ℕ) (fun v => (complete J).degree v = 3) univ
  rw [Nat.cast_id,Fintype.sum_sum_type] at hh
  rw [← hh]
  simp [deg_core h,deg_tip]

end SG

namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


lemma lift_reach {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W}
    (f : V → W) (h : ∀ x y, G.Adj x y → J.Reachable (f x) (f y))
    {v w : V} (hr : G.Reachable v w) : J.Reachable (f v) (f w) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Reachable.rfl
  | cons e _ ih => exact (h _ _ e).trans ih

lemma lift_chain {n : ℕ} (hn : 0 < n) (f : Fin n → B.Place)
    (he : ∀ (i : ℕ) (hi : i+1 < n), internal (f ⟨i,by omega⟩) (f ⟨i+1,hi⟩))
    (j : Fin n) : B.core.Reachable (f ⟨0,hn⟩) (f j) := by
  rcases j with ⟨i,hi⟩
  induction i with
  | zero => exact Reachable.rfl
  | succ i ih =>
    exact (ih (by omega)).trans (adjacent.mpr (.inl (.inl (he i hi)))).reachable

def base (v : Fin B.n) : B.Place := line v ⟨0,by unfold L;omega⟩
def port (v : Fin B.t) : B.Place := hoop v ⟨0,by unfold H;omega⟩

lemma along (v : Fin B.n) (i : Fin B.L) :
    B.core.Reachable (base v) (line v i) :=
  lift_chain (by unfold L;omega) (line v) (fun _ _ => ⟨rfl,rfl⟩) i

lemma around (v : Fin B.t) (i : Fin B.H) :
    B.core.Reachable (port v) (hoop v i) :=
  lift_chain (by unfold H;omega) (hoop v) (fun _ h => hoop_step v h) i

lemma link_reach (d : B.Link) :
    B.core.Reachable (start d) (finish d) :=
  (adjacent.mpr (.inl (.inr ⟨d,rfl,rfl⟩))).reachable

lemma lift_edge (i : Fin B.m) : B.core.Reachable (base (B.u i)) (base (B.v i)) :=
  (along (B.u i) (rightSlot i)).trans ((link_reach (.inl i)).trans
    (along (B.v i) (leftSlot i)).symm)

lemma lift_input (v w : Fin B.n) (h : B.src.Adj v w) :
    B.core.Reachable (base v) (base w) := by
  rw [src,fromRel_adj] at h
  rcases h.2 with ⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩
  · exact lift_edge i
  · exact (lift_edge i).symm

lemma lift_ring (hc : B.src.Connected) (j : Fin B.t) : B.core.Reachable (base B.root) (port j) := by
  exact (lift_reach base lift_input (hc B.root (B.ri j).1)).trans
    ((along _ (ringSlot j)).trans ((link_reach (B:=B) (.inr j)).trans
    (around j ⟨3,by unfold H; omega⟩).symm))

lemma core_connected (hc : B.src.Connected) : B.core.Connected := by
  have ht (x : B.Place) : B.core.Reachable (base B.root) x := by
    rcases x with ⟨v,i⟩|⟨j,i⟩
    · exact (lift_reach base lift_input (hc B.root v)).trans (along v i)
    · exact (lift_ring hc j).trans (around j i)
  let _ : Nonempty B.Place := ⟨base B.root⟩
  exact ⟨fun x y => (ht x).symm.trans (ht y)⟩

variable {V : Type} [Fintype V] {J : SimpleGraph V} [DecidableRel J.Adj]

lemma full_connected (hc : J.Connected) : (complete J).Connected := by
  obtain ⟨z⟩ := hc.nonempty
  have ht (v : V) : (complete J).Reachable (.inl z) (.inl v) :=
    lift_reach Sum.inl (fun x y h => (show (complete J).Adj (.inl x) (.inl y) from h).reachable)
      (hc z v)
  have hm (x : Full J) : (complete J).Reachable (.inl z) x := by
    cases x with
    | inl x => exact ht x
    | inr w =>
      exact (ht w.1).trans (show (complete J).Adj (.inl w.1) (.inr w) from rfl).reachable
  let _ : Nonempty (Full J) := ⟨.inl z⟩
  exact ⟨fun x y => (hm x).symm.trans (hm y)⟩

lemma full_colors (hb : bip J) : bip (complete J) := by
  obtain ⟨f,hf⟩ := hb
  refine ⟨Sum.elim f (fun w => !f w.1),?_⟩
  intro x y e
  cases x with
  | inl x =>
    cases y with
    | inl y => exact hf x y e
    | inr w =>
      change x = w.1 at e
      simp [e]
  | inr w =>
    cases y with
    | inl y =>
      change w.1 = y at e
      simp [e]
    | inr q => exact False.elim e

end SG

namespace SG
open Finset SimpleGraph

variable {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
lemma annihilation_of_subset (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (h : ∑ v ∈ S, G.degree v ≤ G.edgeFinset.card) :
    S.card ≤ G.annihilationNumber := by
  let M := S.val.map (fun v => G.degree v)
  have hm : M ∈ (Finset.Iic (degreeMultiset G)).filter
      (fun t => Multiset.sum t ≤ G.edgeFinset.card) := by
    refine mem_filter.mpr ⟨Finset.mem_Iic.mpr ?_,?_⟩
    · exact Multiset.map_le_map (val_le_iff.mpr (subset_univ S))
    · rw [sum_eq_multiset_sum] at h
      exact h
  have hc : Multiset.card M = S.card := by simp [M]
  rw [← hc]
  exact Finset.le_sup (f:=Multiset.card) hm


lemma bag (s : Multiset ℕ) (h : ∀ d ∈ s, d = 1 ∨ 3 ≤ d) :
    3*s.card ≤ s.sum + 2*s.count 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons d s ih =>
    have hd := h d (by simp)
    have hi := ih (fun x hx => h x (by simp [hx]))
    rw [Multiset.card_cons,Multiset.sum_cons,Multiset.count_cons]
    split <;> omega

lemma annihilate (G : SimpleGraph V) [DecidableRel G.Adj] (w : ℕ)
    (h : ∀ v, G.degree v = 1 ∨ 3 ≤ G.degree v)
    (he : (univ.filter fun v => G.degree v = 1).card + 3*w ≤ G.edgeFinset.card)
    (hbnd : G.edgeFinset.card < (univ.filter fun v => G.degree v = 1).card + 3*w+3)
    (hw : w ≤ (univ.filter fun v => G.degree v = 3).card) :
    G.annihilationNumber = (univ.filter fun v => G.degree v = 1).card + w := by
  classical
  let L := univ.filter fun v => G.degree v = 1
  have hcount : (degreeMultiset G).count 1 = L.card := by
    unfold degreeMultiset L
    rw [Multiset.count_map,← Finset.filter_val,Finset.card_val]
    congr 1; ext v; simp [eq_comm]
  change _ = L.card + w
  change L.card + 3*w ≤ _ at he
  change _ < L.card + 3*w+3 at hbnd
  apply le_antisymm
  · apply Finset.sup_le
    intro s hs
    obtain ⟨hm,hb⟩ := mem_filter.mp hs
    have hsub := Finset.mem_Iic.mp hm
    have hc := Multiset.count_le_of_le 1 hsub
    rw [hcount] at hc
    change s.sum ≤ G.edgeFinset.card at hb
    have hp (d : ℕ) (hd : d ∈ s) : d = 1 ∨ 3 ≤ d := by
      obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hsub hd)
      exact h v
    have := bag s hp
    omega
  · obtain ⟨Q,hQ,hq⟩ := exists_subset_card_eq hw
    have hd : Disjoint L Q := by
      apply Finset.disjoint_left.mpr
      intro v hv hqv
      have : G.degree v = 1 := (mem_filter.mp hv).2
      have : G.degree v = 3 := (mem_filter.mp (hQ hqv)).2
      omega
    have hs : ∑ v ∈ L ∪ Q, G.degree v = L.card + 3*w := by
      rw [sum_union hd,sum_const_nat (m:=1) (fun v hv => (mem_filter.mp hv).2),
        sum_const_nat (m:=3) (fun v hv => (mem_filter.mp (hQ hv)).2)]
      rw [hq,mul_one,Nat.mul_comm w 3]
    have hp := annihilation_of_subset G (S:=L ∪ Q) (hs.le.trans he)
    rwa [card_union_of_disjoint hd,hq] at hp


variable [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj]

lemma exact_a (h : ∀ v, J.degree v ≤ 3) :
    (complete J).annihilationNumber = Fintype.card (Fringe J) + J.edgeFinset.card / 3 := by
  have hl := tot_leaves h
  rw [← light h]
  apply annihilate
  · exact fun v => (cubes h v).imp_right Eq.ge
  · rw [light h,m_complete h]
    omega
  · rw [light h,m_complete h]
    omega
  · rw [heavy h]
    omega

end SG

namespace SG
open Finset SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj]

variable {D : Finset (Full J)} {S : Finset V}

lemma all_tips (h : (complete J).IsKDominating 2 D)
    (x : Fringe J) : Sum.inr x ∈ D := by
  by_contra hh
  have hle : D.filter ((complete J).Adj (.inr x)) ⊆ (complete J).neighborFinset (.inr x) :=
    fun _ hw => (mem_neighborFinset _ _ _).mpr (mem_filter.mp hw).2
  have ht := card_le_card hle
  rw [card_neighborFinset_eq_degree,deg_tip] at ht
  have := h _ hh
  omega

def lifted (J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V) : Finset (Full J) :=
  (S.image Sum.inl)ᶜ

lemma lift_card (J : SimpleGraph V) [DecidableRel J.Adj] (S : Finset V) :
    (lifted J S).card + S.card = Fintype.card (Fringe J) + Fintype.card V := by
  unfold lifted
  have he := card_compl_add_card (S.image (Sum.inl : V → Full J))
  rw [card_image_of_injective _ Sum.inl_injective] at he
  simpa only [Full,Fintype.card_sum,Nat.add_comm (Fintype.card (Fringe J))] using he

lemma project (hd : (complete J).IsKDominating 2 D) :
    ∃ S, lifted J S = D := by
  let S := univ.filter fun v : V => Sum.inl v ∉ D
  use S
  ext x
  cases x with
  | inl v => simp [lifted,S]
  | inr w => simp [lifted,all_tips hd w]

lemma remainder (h : ∀ v, J.degree v ≤ 3) (v : V) :
    ((lifted J S).filter ((complete J).Adj (.inl v))).card +
      (S.filter (J.Adj v)).card = 3 := by
  let T := (complete J).neighborFinset (.inl v)
  have ha : (lifted J S).filter ((complete J).Adj (.inl v)) =
      T.filter fun w => w ∈ lifted J S := by
    ext w; simp [T,and_comm]
  have hb : (S.filter (J.Adj v)).image (Sum.inl : V → Full J) =
      T.filter fun w => w ∉ lifted J S := by
    ext w
    cases w <;> simp [T,lifted,and_comm]
    all_goals intro _; rfl
  rw [ha,← card_image_of_injective (S.filter (J.Adj v)) (@Sum.inl_injective V (Fringe J)),
    hb,card_filter_add_card_filter_not]
  exact (card_neighborFinset_eq_degree _ _).trans (deg_core h v)

lemma lift_iff (h : ∀ v, J.degree v ≤ 3) :
    (complete J).IsKDominating 2 (lifted J S) ↔ diss J S := by
  constructor
  · intro hd x hx y hy z hz he hf
    have hn : Sum.inl x ∉ lifted J S := by simp [lifted,hx]
    have ha := hd _ hn
    have hb := remainder (S:=S) h x
    have hc : (S.filter (J.Adj x)).card ≤ 1 := by omega
    exact card_le_one.mp hc y (mem_filter.mpr ⟨hy,he⟩) z (mem_filter.mpr ⟨hz,hf⟩)
  · intro hd x hx
    cases x with
    | inr w => simp [lifted] at hx
    | inl x =>
      simp [lifted] at hx
      have hc : (S.filter (J.Adj x)).card ≤ 1 := by
        apply card_le_one.mpr
        intro y hy z hz
        exact hd x hx y (mem_filter.mp hy).1 z (mem_filter.mp hz).1
          (mem_filter.mp hy).2 (mem_filter.mp hz).2
      have hb := remainder (S:=S) h x
      omega

lemma exact_g (h : ∀ v, J.degree v ≤ 3) {d : ℕ} (hb : best J d) :
    (complete J).kDominationNumber 2 + d = Fintype.card (Fringe J) + Fintype.card V := by
  have hg : ∃ D, (complete J).IsKDominating 2 D ∧ D.card = (complete J).kDominationNumber 2 :=
    Nat.sInf_mem (s:={n | ∃ D, (complete J).IsKDominating 2 D ∧ D.card = n})
      ⟨_,univ,by intro v hv; exact (hv (mem_univ v)).elim,rfl⟩
  obtain ⟨D,hd,he⟩ := hg
  obtain ⟨S,rfl⟩ := project hd
  have lo := hb.1 _ ((lift_iff h).mp hd)
  have hc := lift_card J S
  obtain ⟨U,hu,hU⟩ := hb.2
  have ht := lift_card J U
  have up : (complete J).kDominationNumber 2 ≤ (lifted J U).card :=
    Nat.sInf_le (s:={n | ∃ D, (complete J).IsKDominating 2 D ∧ D.card = n})
      ⟨_,(lift_iff h).mpr hu,rfl⟩
  omega

end SG

namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


lemma count_degs {V : Type} [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj] (d : ℕ) :
    (degreeMultiset J).count d = ∑ v, if J.degree v = d then 1 else 0 := by
  unfold degreeMultiset
  rw [Multiset.count_map,← Finset.filter_val,Finset.card_val,sum_boole,Nat.cast_id]
  congr 1; ext u; simp [eq_comm]

lemma leaf_count (B : Board) : Fintype.card (Fringe B.core) = 3*B.order-2*B.size := by
  have h := tot_leaves (J:=B.core) subcubic
  rw [card_order,card_size] at h
  omega

lemma count_at (B : Board) (d : ℕ) :
    B.out.degreeMultiset.count d = B.order*(if 3 = d then 1 else 0) +
      (3*B.order-2*B.size)*(if 1 = d then 1 else 0) := by
  unfold out
  rw [count_degs,Fintype.sum_sum_type]
  simp only [deg_core subcubic,deg_tip,sum_const,card_univ,smul_eq_mul,card_order,leaf_count]

lemma balance (B : Board) :
    3*B.order + B.m = 3*B.load + B.size + 2*B.n + B.t := by
  unfold order size load L H
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm B.n 6 B.K,Nat.mul_left_comm B.n 4 B.K,
    Nat.mul_left_comm B.t 6 B.R,Nat.mul_left_comm B.t 4 B.R]
  omega

end SG

namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


def thick {V : Type} (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, G.Adj x y ∧ G.Adj x z ∧ y ≠ z

def outwards (S : Finset B.Place) (x : B.Place) : Prop :=
  ∃ y ∈ S, external x y ∨ external y x

variable {S : Finset B.Place} {x y : B.Place}

lemma parts (h : B.core.Adj x y) :
    (internal x y ∨ internal y x) ∨ (external x y ∨ external y x) := by
  have := adjacent.mp h
  unfold arc at this
  tauto

lemma one_in (h : thick B.core S) (hx : x ∈ S) :
    ∃ y ∈ S, internal x y ∨ internal y x := by
  obtain ⟨v,hv,w,hw,e,f,ne⟩ := h _ hx
  rcases parts e with a|a
  · exact ⟨_,hv,a⟩
  rcases parts f with b|b
  · exact ⟨_,hw,b⟩
  exact (ne (link_unique _ _ _ a b)).elim

lemma two_in (h : thick B.core S) (hx : x ∈ S) (ho : ¬outwards S x) :
    (∃ y ∈ S, internal y x) ∧ (∃ z ∈ S, internal x z) := by
  obtain ⟨v,hv,w,hw,e,f,ne⟩ := h _ hx
  have he := (parts e).resolve_right fun a => ho ⟨v,hv,a⟩
  have hf := (parts f).resolve_right fun a => ho ⟨w,hw,a⟩
  rcases he with a|a <;> rcases hf with b|b
  · exact (ne (next_unique a b)).elim
  · exact ⟨⟨w,hw,b⟩,⟨v,hv,a⟩⟩
  · exact ⟨⟨v,hv,a⟩,⟨w,hw,b⟩⟩
  · exact (ne (prev_unique a b)).elim

lemma long_run (h : thick B.core S) (w : Fin B.n ⊕ Fin B.t)
    (hn : ∃ x ∈ S, tag x = w) (F : B.Place → ℕ) (d : ℕ)
    (hl : ∀ x ∈ S, ∀ y ∈ S, tag x = w → internal x y → F x+1 = F y)
    (hf : ∀ x ∈ S, ∀ y ∈ S, tag x = w → tag y = w →
      outwards S x → outwards S y → F x < F y → F x+d ≤ F y) :
    d+1 ≤ S.card := by
  let T := S.filter fun x => tag x = w
  obtain ⟨v,hv,hw⟩ := hn
  have ht : T.Nonempty := ⟨v,mem_filter.mpr ⟨hv,hw⟩⟩
  obtain ⟨x,hx,hm⟩ := exists_min_image T F ht
  obtain ⟨hs,he⟩ := mem_filter.mp hx
  have hprev (y : B.Place) (hy : y ∈ S) (hi : internal y x) : False := by
    have he' := hi.1.trans he
    have h₁ := hm _ (mem_filter.mpr ⟨hy,he'⟩)
    have h₂ := hl y hy x hs he' hi
    omega
  have ho : outwards S x := by
    by_contra ha
    obtain ⟨y,hy,hi⟩ := (two_in h hs ha).1
    exact hprev _ hy hi
  have hwit (i : ℕ) (hi : i ≤ d) : ∃ y ∈ T, F y = F x+i := by
    induction i with
    | zero => exact ⟨_,hx,rfl⟩
    | succ i ih =>
      obtain ⟨y,hy,hp⟩ := ih (by omega)
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      have hnext : ∃ z ∈ S, internal y z := by
        by_cases hi0 : i = 0
        · subst i
          obtain ⟨z,hz,hz'⟩ := one_in h hy
          rcases hz' with hz'|hz'
          · exact ⟨z,hz,hz'⟩
          have he' := hz'.1.trans hy'
          have h₁ := hm _ (mem_filter.mpr ⟨hz,he'⟩)
          have h₂ := hl z hz y hy he' hz'
          omega
        · have ha : ¬outwards S y := by
            intro hb
            have := hf x hs y hy he hy' ho hb (by omega)
            omega
          exact (two_in h hy ha).2
      obtain ⟨z,hz,hi'⟩ := hnext
      refine ⟨z,mem_filter.mpr ⟨hz,hi'.1.symm.trans hy'⟩,?_⟩
      have := hl y hy z hz hy' hi'
      omega
  have hsub : (range (d+1)).image (fun i => F x+i) ⊆ S.image F := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,he'⟩ := hwit i (Nat.le_of_lt_succ (mem_range.mp hi))
    exact mem_image.mpr ⟨y,(mem_filter.mp hy).1,he'⟩
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e),card_range] at hc
  exact hc

end SG

namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


variable {S : Finset B.Place} {j : Fin B.t}

lemma top_port (_h : ∀ k : Fin B.t, (∃ x ∈ S, tag x = .inr k) → k.val ≤ j.val)
    {x : B.Place} (he : tag x = .inr j) (ho : outwards S x) : pos x = 3 := by
  obtain ⟨y,hy,g⟩ := ho
  rcases g with ⟨d,rfl,rfl⟩|⟨d,rfl,rfl⟩
  · cases d <;> simp [tag,start] at he
  · cases d with
    | inl e => simp [tag,finish] at he
    | inr k => rfl

lemma top_count (h : thick B.core S)
    (hn : ∃ x ∈ S, tag x = .inr j)
    (hm : ∀ k : Fin B.t, (∃ x ∈ S, tag x = .inr k) → k.val ≤ j.val) :
    B.H ≤ S.card := by
  by_cases ha : ∀ a : Fin B.H, hoop (B:=B) j a ∈ S
  · have hs : univ.image (hoop (B:=B) j) ⊆ S := by
      intro x hx; obtain ⟨a,_,rfl⟩ := mem_image.mp hx; exact ha a
    have hi : Function.Injective (hoop (B:=B) j) := by
      intro a b e; simpa [hoop] using e
    have := card_le_card hs
    rwa [card_image_of_injective _ hi,card_univ,Fintype.card_fin] at this
  push Not at ha
  obtain ⟨a,ha⟩ := ha
  let F : B.Place → ℕ := fun x =>
    if pos x < a.val then pos x+B.H-a.val else pos x-a.val
  have hx {x : B.Place} (h₁ : x ∈ S) (h₂ : tag x = .inr j) :
      pos x ≠ a.val ∧ pos x < B.H ∧
        step x = (if pos x+1 = B.H then 0 else pos x+1) := by
    refine ⟨fun e => ha ((determined (y:=hoop (B:=B) j a) h₂ e) ▸ h₁),?_⟩
    rcases x with ⟨v,i⟩|⟨v,i⟩
    · simp [tag] at h₂
    · exact ⟨i.isLt,rfl⟩
  have hl (x : B.Place) (hs : x ∈ S) (y : B.Place) (ht : y ∈ S)
      (hg : tag x = .inr j) (hi : internal x y) : F x+1 = F y := by
    obtain ⟨e₁,e₂,e₃⟩ := hx hs hg
    obtain ⟨e₄,e₅,_⟩ := hx ht (hi.1.symm.trans hg)
    have e₆ := hi.2
    unfold F
    split_ifs at e₃ ⊢ <;> omega
  have hc := long_run h (.inr j) hn F B.H hl (by
    intro x _ y _ hx hy ho hp el
    unfold F at el
    rw [top_port hm hx ho,top_port hm hy hp] at el
    exact (lt_irrefl _ el).elim)
  omega

lemma any_ring (h : thick B.core S)
    (hn : ∃ j : Fin B.t, ∃ x ∈ S, tag x = .inr j) : B.H ≤ S.card := by
  classical
  let T := univ.filter fun j : Fin B.t => ∃ x ∈ S, tag x = .inr j
  obtain ⟨k,hk⟩ := hn
  have ht : T.Nonempty := ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  obtain ⟨j,hj,hm⟩ := exists_max_image T Fin.val ht
  exact top_count h (j:=j) (mem_filter.mp hj).2
    (fun l hl => hm l (mem_filter.mpr ⟨mem_univ _,hl⟩))

end SG

namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


variable {S : Finset B.Place} {x y : B.Place}

def native (x : B.Place) (e : Fin B.m) (c : Bool) : Prop :=
  pos x = 6*(B.R*(level e c).val)+(if c then 1 else 4)

lemma native_port (h : ¬ ∃ j : Fin B.t, ∃ x ∈ S, tag x = .inr j)
    (hx : x ∈ S) (ho : outwards S x) : ∃ e : Fin B.m, ∃ c, native x e c := by
  obtain ⟨y,hy,g⟩ := ho
  rcases g with ⟨d,rfl,rfl⟩|⟨d,rfl,rfl⟩
  · cases d with
    | inl e => exact ⟨e,false,rfl⟩
    | inr j => exact (h ⟨j,_,hy,rfl⟩).elim
  · cases d with
    | inl e => exact ⟨e,true,rfl⟩
    | inr j => exact (h ⟨j,_,hx,rfl⟩).elim

lemma native_range {e : Fin B.m} {q : Bool} (h : native x e q) :
    6*(B.R*(level e q).val)+1 ≤ pos x ∧ pos x ≤ 6*(B.R*(level e q).val)+4 := by
  unfold native at h
  split at h <;> omega

lemma far_ports {e f : Fin B.m} {p q : Bool} (he : native x e p) (hf : native y f q)
    (hp : pos x < pos y) : pos x+(6*B.R-3) ≤ pos y := by
  have hne : level e p ≠ level f q := by
    intro hh
    have hs : p = q := by
      have ht := congrArg Fin.val hh
      cases p <;> cases q <;> simp only [level,Bool.toNat_true,Bool.toNat_false] at ht <;>
        first | rfl | omega
    unfold native at he hf
    rw [hh,hs] at he
    omega
  obtain ⟨a,b⟩ := native_range he
  obtain ⟨c,d⟩ := native_range hf
  have h₀ := B.stride
  rcases (ne_iff_lt_or_gt.mp hne) with h|h
  · have hh := Nat.mul_le_mul_left B.R (show (level e p).val+1 ≤ (level f q).val from h)
    rw [Nat.mul_succ] at hh
    omega
  · have hh := Nat.mul_le_mul_left B.R (show (level f q).val+1 ≤ (level e p).val from h)
    rw [Nat.mul_succ] at hh
    omega

lemma no_ring (hd : thick B.core S) (hs : S.Nonempty)
    (hn : ¬ ∃ j : Fin B.t, ∃ x ∈ S, tag x = .inr j) : 6*B.R-2 ≤ S.card := by
  obtain ⟨w,hw⟩ := hs
  have hh : ∀ x ∈ S, step x = pos x+1 := by
    intro x hx
    rcases x with ⟨v,i⟩|⟨j,i⟩
    · rfl
    · exact (hn ⟨j,_,hx,rfl⟩).elim
  have h := long_run hd (tag w) ⟨w,hw,rfl⟩ pos (6*B.R-3)
    (fun x hx y _ _ h => (hh x hx).symm.trans h.2)
    (by intro x hx y hy _ _ ho hp hl
        obtain ⟨_,_,hi⟩ := native_port hn hx ho
        obtain ⟨_,_,hj⟩ := native_port hn hy hp
        exact far_ports hi hj hl)
  omega

end SG

namespace SG
open Finset SimpleGraph

open Board

variable {B : Board}


variable {V : Type} [Fintype V] {J : SimpleGraph V} [DecidableRel J.Adj]

lemma no_tip {U : Finset (Full J)} (hd : thick (complete J) U)
    (x : Fringe J) : Sum.inr x ∉ U := by
  intro hx
  obtain ⟨y,_,z,_,e,f,h⟩ := hd _ hx
  have hh (v : Full J) (he : (complete J).Adj (.inr x) v) : v = .inl x.1 := by
    cases v with
    | inl v => exact congrArg Sum.inl (Eq.symm he)
    | inr w => exact False.elim he
  exact h ((hh _ e).trans (hh _ f).symm)

lemma strip {U : Finset (Full J)} (hd : thick (complete J) U)
    (hn : U.Nonempty) : ∃ S, thick J S ∧ S.Nonempty ∧ S.card ≤ U.card := by
  classical
  let S := univ.filter fun x : V => Sum.inl x ∈ U
  have toCore {x : Full J} (hx : x ∈ U) : ∃ v ∈ S, x = .inl v := by
    cases x with
    | inl v => exact ⟨v,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
    | inr w => exact (no_tip hd w hx).elim
  refine ⟨S,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,z,hz,e,f,h⟩ := hd _ (mem_filter.mp hx).2
    obtain ⟨y,hy',rfl⟩ := toCore hy
    obtain ⟨z,hz',rfl⟩ := toCore hz
    exact ⟨y,hy',z,hz',e,f,fun a => h (congrArg Sum.inl a)⟩
  · obtain ⟨w,hw⟩ := hn
    obtain ⟨v,hv,_⟩ := toCore hw
    exact ⟨v,hv⟩
  · exact card_le_card_of_injOn Sum.inl (fun _ h => (mem_filter.mp h).2)
      (Sum.inl_injective.injOn)

lemma high_girth {U : Finset (Full B.core)} (hd : thick B.out U)
    (hn : U.Nonempty) : 6*B.R-2 ≤ U.card := by
  obtain ⟨S,hs,hu,hc⟩ := strip hd hn
  by_cases hr : ∃ j : Fin B.t, ∃ x ∈ S, tag x = .inr j
  · have := any_ring hs hr
    unfold H at this
    omega
  · exact (no_ring hs hu hr).trans hc

end SG
