module
public import Spines

@[expose] public section

namespace Equality
open Finset SimpleGraph Total
variable {V : Type*} {G : SimpleGraph V} {C D : Ring G} {x y : V} {i j : ℕ}

/-- Undirected edge membership, independent of the listing orientation. -/
def Ring.hasEdge (C : Ring G) (x y : V) : Prop :=
  ∃ i < C.n,
    (C.vertex i = x ∧ C.vertex (right C.n i) = y) ∨
    (C.vertex i = y ∧ C.vertex (right C.n i) = x)

/-- Two distinct simple cycles never share an edge. A cycle is identified
by its edge set, so different starts and orientations are immaterial. -/
def EdgeCactus (G : SimpleGraph V) : Prop :=
  ∀ C D : Ring G, (∃ x y, C.hasEdge x y ∧ D.hasEdge x y) →
    ∀ x y, C.hasEdge x y ↔ D.hasEdge x y

lemma Ring.has_step (C : Ring G) (hi : i < C.n) :
    C.hasEdge (C.vertex i) (C.vertex (right C.n i)) :=
  ⟨i,hi,.inl ⟨rfl,rfl⟩⟩

lemma Ring.has_first (C : Ring G) : C.hasEdge (C.vertex 0) (C.vertex 1) := by
  have := C.has_step C.zero_lt
  rwa [C.next_zero] at this

variable [DecidableEq V]

lemma Ring.hasEdge.mem (h : C.hasEdge x y) : x ∈ C.verts := by
  obtain ⟨i,hi,(⟨rfl,_⟩|⟨_,rfl⟩)⟩ := h
  · exact C.mem hi
  · exact C.mem (right_lt hi)

lemma EdgeCactus.common (hG : EdgeCactus G) (h₀ : D.vertex 0 = C.vertex 0)
    (h₁ : D.vertex 1 = C.vertex 1) : D.verts = C.verts := by
  have hd := D.has_first
  rw [h₀,h₁] at hd
  have he := hG C D ⟨_,_,C.has_first,hd⟩
  ext x
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := D.from_mem h
    exact ((he _ _).mpr (D.has_step hi)).mem
  · intro h
    obtain ⟨i,hi,rfl⟩ := C.from_mem h
    exact ((he _ _).mp (C.has_step hi)).mem

namespace Ring
omit [DecidableEq V] in
def chord (C : Ring G) (j : ℕ) (hj : j < C.n) (h₂ : 2 ≤ j)
    (ha : G.Adj (C.vertex 0) (C.vertex j)) : Ring G where
  n := j+1
  vertex := C.vertex
  size := by omega
  inj := fun a h b k => C.inj a (by omega) b (by omega)
  edge := by
    intro a h
    by_cases he : a+1 < j+1
    · have hx := C.edge a (by omega)
      rwa [show right (j+1) a = right C.n a by unfold right;split_ifs <;> omega]
    · rw [show right (j+1) a = 0 by unfold right;split <;> omega,
        show a = j by omega]
      exact ha.symm

lemma no_chord_zero (hG : EdgeCactus G) (hj : j < C.n)
    (ha : G.Adj (C.vertex 0) (C.vertex j)) : j = 1 ∨ j+1 = C.n := by
  have hn : j ≠ 0 := fun he => ha.ne (congrArg C.vertex he.symm)
  by_cases he : j = 1
  · exact .inl he
  let D := C.chord j hj (by omega) ha
  have heq := hG.common (D:=D) (C:=C) rfl rfl
  have hs := congrArg Finset.card heq
  rw [D.card,C.card] at hs
  exact .inr hs

lemma no_chord (hG : EdgeCactus G) (hi : i < C.n) (hj : j < C.n)
    (ha : G.Adj (C.vertex i) (C.vertex j)) :
    j = left C.n i ∨ j = right C.n i := by
  obtain ⟨k,hk,hk'⟩ := turn_onto hi hj
  let D := C.rotate i hi
  have h₀ : D.vertex 0 = C.vertex i := C.rotate_zero hi
  have hk'' : D.vertex k = C.vertex j := congrArg C.vertex hk'
  have he : G.Adj (D.vertex 0) (D.vertex k) := by rwa [h₀,hk'']
  have hp : k = 1 ∨ k+1 = C.n := no_chord_zero (C:=D) hG hk he
  unfold turn at hk'
  unfold left right
  split_ifs at * <;> omega

/-- Use a path through vertices outside the ring to close the arc from 0 to j. -/
def detour (C : Ring G) {H : Finset V} (j : ℕ) (hj : j < C.n) (hp : 0 < j)
    (P : Spine G H y x) (hs : ∀ a ∈ H, a ∉ C.verts)
    (hx : G.Adj (C.vertex 0) x) (hy : G.Adj (C.vertex j) y) : Ring G where
  n := j + P.k + 2
  vertex a := if a ≤ j then C.vertex a else P.val (a-j-1)
  size := by omega
  inj := by
    intro a ha b hb he
    split_ifs at he with h₁ h₂ h₂
    · exact C.inj a (by omega) b (by omega) he
    · exact (hs _ (P.mem (b-j-1) (by omega)) (he ▸ C.mem (show a < C.n by omega))).elim
    · exact (hs _ (P.mem (a-j-1) (by omega)) (he.symm ▸ C.mem (show b < C.n by omega))).elim
    · have := P.inj (a-j-1) (by omega) (b-j-1) (by omega) he
      omega
  edge := by
    intro a ha
    by_cases he : a < j
    · have he' := C.edge a (by omega)
      rw [ite_eq_left (show a ≤ j by omega),show right (j+P.k+2) a = a+1 by
        unfold right;split <;> omega,ite_eq_left (show a+1 ≤ j by omega)]
      rwa [show right C.n a = a+1 by unfold right;split <;> omega] at he'
    by_cases he' : a = j
    · subst a
      rw [ite_eq_left (Nat.le_refl _),show right (j+P.k+2) j = j+1 by
        unfold right;split <;> omega,ite_eq_right (show ¬j+1 ≤ j by omega),
        show j+1-j-1 = 0 by omega,P.start]
      exact hy
    rw [ite_eq_right (show ¬a ≤ j by omega)]
    by_cases hf : a+1 < j+P.k+2
    · rw [show right (j+P.k+2) a = a+1 by unfold right;split <;> omega,
        ite_eq_right (show ¬a+1 ≤ j by omega),show a+1-j-1 = a-j-1+1 by omega]
      exact P.edge _ (by omega)
    · rw [show right (j+P.k+2) a = 0 by unfold right;split <;> omega,
        ite_eq_left (Nat.zero_le j),show a-j-1 = P.k by omega,P.last]
      exact hx.symm

lemma no_detour_zero (hG : EdgeCactus G) {H : Finset V} (hj : j < C.n)
    (hh : Joined G H) (hs : ∀ a ∈ H, a ∉ C.verts)
    (hx : Sees G H (C.vertex 0)) (hy : Sees G H (C.vertex j)) :
    j = 0 := by
  by_contra hn
  have hp : 0 < j := by omega
  obtain ⟨x,hx,h₀⟩ := hx
  obtain ⟨y,hy,hj'⟩ := hy
  obtain ⟨P⟩ := hh.spine hy hx
  let D := C.detour j hj hp P hs h₀ hj'
  have hv₀ : D.vertex 0 = C.vertex 0 := by simp [D,detour]
  have hv₁ : D.vertex 1 = C.vertex 1 := by simp [D,detour,show 1 ≤ j by omega]
  have hm : D.vertex (j+1) ∈ D.verts := D.mem
    (show j+1 < j+P.k+2 by omega)
  have he : D.vertex (j+1) = y := by
    change (if j+1 ≤ j then C.vertex (j+1) else P.val (j+1-j-1)) = y
    rw [ite_eq_right (by omega),show j+1-j-1 = 0 by omega,P.start]
  rw [he,hG.common hv₀ hv₁] at hm
  exact hs _ hy hm

lemma no_detour (hG : EdgeCactus G) {H : Finset V} (hi : i < C.n) (hj : j < C.n)
    (hh : Joined G H) (hs : ∀ a ∈ H, a ∉ C.verts)
    (hx : Sees G H (C.vertex i)) (hy : Sees G H (C.vertex j)) :
    i = j := by
  obtain ⟨k,hk,he⟩ := turn_onto hi hj
  let D := C.rotate i hi
  have hv : D.verts = C.verts := C.rotate_verts hi
  have h₀ : D.vertex 0 = C.vertex i := C.rotate_zero hi
  have hk' : D.vertex k = C.vertex j := congrArg C.vertex he
  have hz := no_detour_zero hG (C:=D) hk hh (by rwa [hv]) (by rwa [h₀]) (by rwa [hk'])
  rw [hz,h₀] at hk'
  exact C.inj _ hi _ hj hk'

end Ring
end Equality
