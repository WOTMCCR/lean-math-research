module
public import Local

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {n i j : ℕ}

lemma right_lt (hi : i < n) : right n i < n := by unfold right;split <;> omega
lemma left_lt (hi : i < n) : left n i < n := by unfold left;split <;> omega
lemma left_right (hi : i < n) : left n (right n i) = i := by
  by_cases h : i+1 < n
  · simp [right,h,left]
  · simp [right,h,left]; omega
lemma right_left (hi : i < n) : right n (left n i) = i := by
  unfold right left;split_ifs <;> omega
lemma left_ne_right (hn : 3 ≤ n) (hi : i < n) : left n i ≠ right n i := by
  unfold left right;split_ifs <;> omega
lemma right_ne (hn : 3 ≤ n) (hi : i < n) : right n i ≠ i := by
  unfold right;split <;> omega
lemma left_ne (hn : 3 ≤ n) (_hi : i < n) : left n i ≠ i := by
  unfold left;split <;> omega

def turn (n t i : ℕ) : ℕ := if t+i < n then t+i else t+i-n

lemma turn_lt (ht : j < n) (hi : i < n) : turn n j i < n := by
  unfold turn;split <;> omega
lemma turn_reverse (ht : j < n) (hi : i < n) :
    turn n (n-j) (turn n j i) = i := by unfold turn;split_ifs <;> omega
lemma turn_inj (ht : j < n) {a b : ℕ} (ha : a < n) (hb : b < n)
    (he : turn n j a = turn n j b) : a = b := by
  have h := congrArg (turn n (n-j)) he
  rwa [turn_reverse ht ha,turn_reverse ht hb] at h
lemma turn_right (ht : j < n) (hi : i < n) :
    turn n j (right n i) = right n (turn n j i) := by
  unfold turn right;split_ifs <;> omega
lemma turn_onto (ht : j < n) (hi : i < n) :
    ∃ k < n, turn n j k = i := by
  by_cases h : j ≤ i
  · exact ⟨i-j,by omega,by unfold turn;split <;> omega⟩
  · exact ⟨n+i-j,by omega,by unfold turn;split <;> omega⟩

variable {V : Type*} {G : SimpleGraph V} {U : Finset V}

namespace Ring

variable (C : Ring G)

lemma zero_lt : 0 < C.n := by have := C.size;omega
lemma one_lt : 1 < C.n := by have := C.size;omega

lemma ne (hi : i < C.n) (hj : j < C.n) (hne : i ≠ j) : C.vertex i ≠ C.vertex j :=
  fun h => hne (C.inj i hi j hj h)

lemma prev (hi : i < C.n) : G.Adj (C.vertex i) (C.vertex (left C.n i)) := by
  have h := (C.edge _ (left_lt hi)).symm
  rwa [right_left hi] at h

lemma next_zero : right C.n 0 = 1 := by unfold right;split <;> have := C.size <;> omega

lemma first_edge : G.Adj (C.vertex 0) (C.vertex 1) := by
  have h := C.edge 0 C.zero_lt
  rwa [C.next_zero] at h

def rotate (t : ℕ) (ht : t < C.n) : Ring G where
  n := C.n
  vertex i := C.vertex (turn C.n t i)
  size := C.size
  inj := fun _ ha _ hb he => turn_inj ht ha hb
    (C.inj _ (turn_lt ht ha) _ (turn_lt ht hb) he)
  edge := by
    intro i hi
    rw [turn_right ht hi]
    exact C.edge _ (turn_lt ht hi)

lemma rotate_zero (ht : j < C.n) : (C.rotate j ht).vertex 0 = C.vertex j := by
  simp [rotate,turn,ht]

variable [DecidableEq V]

lemma mem (hi : i < C.n) : C.vertex i ∈ C.verts := mem_image_of_mem _ (mem_range.mpr hi)

lemma from_mem {x : V} (hx : x ∈ C.verts) : ∃ i < C.n, x = C.vertex i := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact ⟨i,mem_range.mp hi,rfl⟩

omit [DecidableEq V] in
lemma injOn : Set.InjOn C.vertex (↑(range C.n) : Set ℕ) :=
  fun i hi j hj h => C.inj i (mem_range.mp hi) j (mem_range.mp hj) h

lemma card : C.verts.card = C.n := by rw [verts,card_image_of_injOn C.injOn,card_range]

lemma rotate_verts (ht : j < C.n) : (C.rotate j ht).verts = C.verts := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := (C.rotate j ht).from_mem hx
    exact C.mem (turn_lt ht hi)
  · intro hx
    obtain ⟨i,hi,rfl⟩ := C.from_mem hx
    obtain ⟨k,hk,he⟩ := turn_onto ht hi
    have h : C.vertex (turn C.n j k) ∈ (C.rotate j ht).verts :=
      (C.rotate j ht).mem hk
    rwa [he] at h

lemma rotate_occupied (ht : j < C.n) (i : ℕ) :
    (C.rotate j ht).occupied U i ↔ C.occupied U (turn C.n j i) := by
  unfold occupied
  rw [C.rotate_verts ht]
  rfl

lemma rotate_occupied_zero (ht : j < C.n) :
    (C.rotate j ht).occupied U 0 ↔ C.occupied U j := by
  unfold occupied
  rw [C.rotate_verts ht,C.rotate_zero ht]

lemma exists_occupied (h : Joined G U) (hsub : C.verts ⊆ U) (hp : C.verts ≠ U) :
    ∃ i < C.n, C.occupied U i := by
  have ht : ¬ U ⊆ C.verts := fun h => hp (Subset.antisymm hsub h)
  obtain ⟨x,hx,y,hy,hny,hxy⟩ := h.2 C.verts hsub ⟨_,C.mem C.zero_lt⟩ (not_subset.mp ht)
  obtain ⟨i,hi,rfl⟩ := C.from_mem hx
  exact ⟨i,hi,y,hy,hny,hxy⟩

lemma inside_lower [DecidableRel G.Adj] (hsub : C.verts ⊆ U) (hi : i < C.n) :
    2 ≤ inside G U (C.vertex i) :=
  inside_ge_two (hsub (C.mem (left_lt hi))) (hsub (C.mem (right_lt hi)))
    (C.ne (left_lt hi) (right_lt hi) (left_ne_right C.size hi)) (C.prev hi) (C.edge _ hi)

lemma sum_verts (f : V → ℕ) : ∑ x ∈ C.verts, f x = ∑ i ∈ range C.n, f (C.vertex i) :=
  sum_image C.injOn

end Ring

end Equality
