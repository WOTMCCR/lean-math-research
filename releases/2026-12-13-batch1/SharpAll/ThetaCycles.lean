module
public import ThetaGeometry
public import FreeRings

@[expose] public section

namespace Equality
open Finset SimpleGraph Total
variable {V : Type*} {G : SimpleGraph V} [Fintype V]
  {T : Theta G} {x : V} {i j : ℕ} {p q r : Fin 3}

namespace Theta

def tour (T : Theta G) (p q : Fin 3) (i : ℕ) :=
  if i ≤ (T.arm p).k then (T.arm p).val i else
    (T.arm q).val ((T.arm p).k + (T.arm q).k - i)

lemma tour_forward (T : Theta G) (p q : Fin 3) (hi : i ≤ (T.arm p).k) :
    T.tour p q i = (T.arm p).val i := by
  simp [tour,hi]

lemma tour_back (T : Theta G) (p q : Fin 3) (hi : (T.arm p).k ≤ i) :
    T.tour p q i = (T.arm q).val ((T.arm p).k + (T.arm q).k - i) := by
  unfold tour
  split
  · next hh =>
    rw [show i = (T.arm p).k by omega, (T.arm p).last,
      show (T.arm p).k + (T.arm q).k - (T.arm p).k = (T.arm q).k by omega, (T.arm q).last]
  · rfl

lemma tour_edge (T : Theta G) (p q : Fin 3) (hi : i < (T.arm p).k + (T.arm q).k) :
    G.Adj (T.tour p q i) (T.tour p q (right ((T.arm p).k + (T.arm q).k) i)) := by
  have e : T.tour p q (right ((T.arm p).k + (T.arm q).k) i) = T.tour p q (i+1) := by
    unfold right
    split
    · rfl
    · rw [T.tour_forward _ _ (Nat.zero_le _),T.tour_back _ _ (by omega),
        show (T.arm p).k + (T.arm q).k - (i+1) = 0 by omega,
        (T.arm p).start,(T.arm q).start]
  rw [e]
  by_cases h : i < (T.arm p).k
  · rw [T.tour_forward _ _ h.le,T.tour_forward _ _ (by omega)]
    exact (T.arm p).edge _ h
  · rw [T.tour_back _ _ (by omega),T.tour_back _ _ (by omega)]
    have he := (T.arm q).edge ((T.arm p).k + (T.arm q).k - (i+1)) (by omega)
    rw [show (T.arm p).k + (T.arm q).k - (i+1) + 1 =
      (T.arm p).k + (T.arm q).k - i by omega] at he
    exact he.symm

def ring (T : Theta G) (hne : p ≠ q) : Ring G where
  n := (T.arm p).k + (T.arm q).k
  vertex := T.tour p q
  size := T.simple p q hne
  inj := by
    intro i hi j hj he
    unfold tour at he
    split_ifs at he with hi' hj' hj'
    · exact (T.arm p).inj _ hi' _ hj' he
    · exact (away ⟨_,by omega,by omega,rfl⟩ (Ne.symm hne) hi' he.symm).elim
    · exact (away ⟨_,by omega,by omega,rfl⟩ (Ne.symm hne) hj' he).elim
    · have := (T.arm q).inj _ (by omega) _ (by omega) he
      omega
  edge := fun _ hi => T.tour_edge _ _ hi

variable [DecidableEq V] [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
lemma ring_proper (T : Theta G) (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q)
    (hr : 1 < (T.arm r).k) : (T.ring hpq).verts ≠ univ := by
  intro e
  have hx : (T.arm r).val 1 ∈ (T.ring hpq).verts := by rw [e];exact mem_univ _
  obtain ⟨i,hi,he⟩ := (T.ring hpq).from_mem hx
  have h : (T.arm r).Internal ((T.arm r).val 1) := ⟨1,by decide,hr,rfl⟩
  change (T.arm r).val 1 = T.tour p q i at he
  unfold tour at he
  split at he
  · next hh => exact away h hrp hh he
  · next hh => exact away h hrq (by omega) he

def uniform (T : Theta G) (d : ℕ) := ∀ p, (T.arm p).k % 4 = d

lemma pair_law (T : Theta G) (hg : G.Connected) (h : SharpNow G)
    (hpq : p ≠ q) (hrp : r ≠ p) (hrq : r ≠ q) :
    ((T.arm p).k + (T.arm q).k) % 4 ≠ 0 ∧
    (1 < (T.arm r).k → ((T.arm p).k + (T.arm q).k) % 4 = 2) :=
  ⟨(T.ring hpq).no_four_multiple hg h,
   fun hr => (T.ring hpq).proper_mod hg h (T.ring_proper hpq hrp hrq hr)⟩

lemma residues (T : Theta G) (hg : G.Connected) (h : SharpNow G) :
    T.uniform 1 ∨ T.uniform 3 := by
  have hab := T.simple 0 1 (by decide)
  have hac := T.simple 0 2 (by decide)
  have hbc := T.simple 1 2 (by decide)
  have h₁ := T.pair_law (p:=0) (q:=1) (r:=2) hg h (by decide) (by decide) (by decide)
  have h₂ := T.pair_law (p:=0) (q:=2) (r:=1) hg h (by decide) (by decide) (by decide)
  have h₃ := T.pair_law (p:=1) (q:=2) (r:=0) hg h (by decide) (by decide) (by decide)
  have hh : ((T.arm 0).k%4 = 1 ∧ (T.arm 1).k%4 = 1 ∧ (T.arm 2).k%4 = 1) ∨
      ((T.arm 0).k%4 = 3 ∧ (T.arm 1).k%4 = 3 ∧ (T.arm 2).k%4 = 3) := by
    omega
  rcases hh with hh | hh
  · left
    intro p
    rcases cases3 p with rfl|rfl|rfl
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2
  · right
    intro p
    rcases cases3 p with rfl|rfl|rfl
    · exact hh.1
    · exact hh.2.1
    · exact hh.2.2

end Theta
end Equality
