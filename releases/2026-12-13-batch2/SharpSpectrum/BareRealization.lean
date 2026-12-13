module
public import DegreeBags

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

namespace Belt

variable {n i j : ℕ} (hn : 3 ≤ n)

def label (i : ℕ) : Fin n := ⟨if i < n then i else 0,by split <;> omega⟩

lemma val (hi : i < n) : (label hn i).val = i := by simp [label,hi]

lemma on (x : Fin n) : label hn x.val = x := Fin.ext (val hn x.isLt)

lemma iff_eq (hi : i < n) (hj : j < n) : label hn i = label hn j ↔ i = j :=
  ⟨fun e => (val hn hi).symm.trans ((congrArg Fin.val e).trans (val hn hj)),congrArg _⟩

def wheel : SimpleGraph (Fin n) where
  Adj x y := y.val = right n x.val ∨ y.val = left n x.val
  symm := ⟨by
    intro a b h
    rcases h with e|e
    · right;rw [e,left_right a.isLt]
    · left;rw [e,right_left a.isLt]⟩
  loopless := ⟨by
    intro a h
    exact h.elim (right_ne hn a.isLt).symm (left_ne hn a.isLt).symm⟩

instance wheel_dec : DecidableRel (wheel hn).Adj := fun _ _ => by
  unfold wheel;dsimp;infer_instance

lemma wheel_step (hi : i < n) : (wheel hn).Adj (label hn i) (label hn (right n i)) :=
  .inl (by rw [val hn (right_lt hi),val hn hi])

lemma neighbours (x : Fin n) :
    (wheel hn).neighborFinset x = {label hn (left n x.val),label hn (right n x.val)} := by
  ext y
  simp only [mem_neighborFinset,mem_insert,mem_singleton,Fin.ext_iff,
    val hn (left_lt x.isLt),val hn (right_lt x.isLt)]
  exact or_comm

lemma degree_two (x : Fin n) : (wheel hn).degree x = 2 := by
  rw [← card_neighborFinset_eq_degree,neighbours]
  exact card_pair (fun h => left_ne_right hn x.isLt
    ((iff_eq hn (left_lt x.isLt) (right_lt x.isLt)).mp h))

lemma connected : (wheel hn).Connected := by
  refine (wheel hn).connected_iff_exists_forall_reachable.mpr ⟨label hn 0,?_⟩
  intro x
  have h : ∀ i < n, (wheel hn).Reachable (label hn 0) (label hn i) := by
    intro i
    induction i with
    | zero => intro _;exact Reachable.rfl
    | succ i ih =>
      intro hi
      have hh := wheel_step hn (show i < n by omega)
      rw [show right n i = i+1 by simp [right,hi]] at hh
      exact (ih (by omega)).trans hh.reachable
  rw [← on hn x]
  exact h _ x.isLt

def rim : Ring (wheel hn) where
  n := n
  vertex := label hn
  size := hn
  inj _ hi _ hj := (iff_eq hn hi hj).mp
  edge _ hi := wheel_step hn hi

lemma rim_all : (rim hn).verts = univ := by
  apply eq_univ_iff_forall.mpr
  intro x
  exact mem_image.mpr ⟨x.val,mem_range.mpr x.isLt,on hn x⟩

lemma wheel_cactus : EdgeCactus (wheel hn) := by
  apply cactus_theta.mpr
  rintro ⟨T⟩
  have h := T.floor_le _ T.left_in
  have htop := inside_mono (G:=wheel hn) (subset_univ T.verts) T.a
  rw [degree_at,degree_two] at htop
  simp [Theta.floorDeg,T.ne] at h
  omega

lemma wheel_bag : degreeMultiset (wheel hn) = Multiset.replicate n 2 := by
  apply Multiset.eq_replicate.mpr
  refine ⟨by simp [degreeMultiset],?_⟩
  intro k hk
  obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hk
  exact degree_two hn x

theorem realize (hl : n%4 ≠ 0) :
    (wheel hn).totalDominationNumber = (wheel hn).annihilationNumber + 1 :=
  (cactus_iff (connected hn) (by rw [Fintype.card_fin];omega) (wheel_cactus hn)).mpr
    (.cycle (rim hn) (rim_all hn) hl)

end Belt
end Equality
