module
public import ThetaEar

@[expose] public section

namespace Equality
open Finset SimpleGraph Total
variable {V : Type*} {G : SimpleGraph V} [Fintype V]
  {C D : Ring G} {a b : V} {i j : ℕ}

namespace Ring

def wrapEnd (n i : ℕ) := if i < n then i else 0

lemma wrap_lt {n i : ℕ} (hn : 0 < n) : wrapEnd n i < n := by
  unfold wrapEnd;split <;> omega

omit [Fintype V] in
lemma wrap_inj (D : Ring G) (hi : 0 < i) (hi' : i ≤ D.n)
    (hj : 0 < j) (hj' : j ≤ D.n)
    (e : D.vertex (wrapEnd D.n i) = D.vertex (wrapEnd D.n j)) : i = j := by
  have h := D.inj _ (wrap_lt D.zero_lt) _ (wrap_lt D.zero_lt) e
  unfold wrapEnd at h
  split_ifs at h <;> omega

/-- The last point may be the initial point of the listing,
but the initial index of the segment is strictly positive. -/
def segment (D : Ring G) (h₀ : 0 < i) (hij : i < j) (hj : j ≤ D.n) :
    Spine G univ (D.vertex i) (D.vertex (wrapEnd D.n j)) where
  k := j-i
  val t := D.vertex (wrapEnd D.n (i+t))
  start := by simp [wrapEnd,show i < D.n by omega]
  last := by rw [show i+(j-i)=j by omega]
  mem := fun _ _ => mem_univ _
  inj := by
    intro u hu v hv e
    have := D.wrap_inj (i:=i+u) (j:=i+v) (by omega) (by omega) (by omega) (by omega) e
    omega
  edge := by
    intro u hu
    have he := D.edge (i+u) (by omega)
    rw [show wrapEnd D.n (i+u) = i+u by unfold wrapEnd;split <;> omega,
      show wrapEnd D.n (i+(u+1)) = right D.n (i+u) by
        unfold wrapEnd right;split_ifs <;> omega]
    exact he

variable [DecidableEq V]

lemma return_path (h₀ : 0 < i) (hi : i+1 < D.n) (hx : D.vertex i ∈ C.verts)
    (hy : D.vertex (i+1) ∉ C.verts) (hz : D.vertex 0 ∈ C.verts) :
    Nonempty (Theta G) := by
  have he : ∃ k, i+1 < k ∧ k ≤ D.n ∧ D.vertex (wrapEnd D.n k) ∈ C.verts :=
    ⟨D.n,hi,le_refl _,by simp [wrapEnd,hz]⟩
  let j := Nat.find he
  obtain ⟨hj,hj',hv⟩ : i+1 < j ∧ j ≤ D.n ∧ D.vertex (wrapEnd D.n j) ∈ C.verts :=
    Nat.find_spec he
  have hne : D.vertex i ≠ D.vertex (wrapEnd D.n j) := by
    intro e
    have h : D.vertex (wrapEnd D.n i) = D.vertex (wrapEnd D.n j) := by
      rwa [show wrapEnd D.n i = i by unfold wrapEnd; split <;> omega]
    have := D.wrap_inj h₀ (by omega) (by omega) hj' h
    omega
  let P := D.segment h₀ (show i < j by omega) hj'
  apply C.ear hx hv hne P
  · rintro z ⟨t,ht,ht',rfl⟩
    change t < j-i at ht'
    change D.vertex (wrapEnd D.n (i+t)) ∉ C.verts
    by_cases h : t = 1
    · subst t
      rwa [show wrapEnd D.n (i+1) = i+1 by unfold wrapEnd;split <;> omega]
    intro hh
    exact Nat.find_min he (show i+t < j by omega) ⟨by omega,by omega,hh⟩
  · left
    change 1 < j-i
    omega

lemma outside_theta (h₀ : D.vertex 0 ∈ C.verts) (h₁ : D.vertex 1 ∈ C.verts)
    (hout : ¬ D.verts ⊆ C.verts) : Nonempty (Theta G) := by
  obtain ⟨z,hz,hn⟩ := not_subset.mp hout
  obtain ⟨t,ht,rfl⟩ := D.from_mem hz
  have he : ∃ i, i < D.n ∧ D.vertex i ∉ C.verts := ⟨t,ht,hn⟩
  let j := Nat.find he
  obtain ⟨hj,ho⟩ : j < D.n ∧ D.vertex j ∉ C.verts := Nat.find_spec he
  have hn₀ : j ≠ 0 := fun h => ho (h.symm ▸ h₀)
  have hn₁ : j ≠ 1 := fun h => ho (h.symm ▸ h₁)
  have hi : D.vertex (j-1) ∈ C.verts := by
    by_contra hh
    exact Nat.find_min he (show j-1 < j by omega) ⟨by omega,hh⟩
  apply return_path (D:=D) (i:=j-1) (by omega) (by omega) hi _ h₀
  rwa [show j-1+1=j by omega]

omit [Fintype V] in
lemma hasEdge.snd (h : C.hasEdge a b) : b ∈ C.verts := by
  obtain ⟨i,hi,(⟨_,rfl⟩|⟨rfl,_⟩)⟩ := h
  · exact C.mem (right_lt hi)
  · exact C.mem hi

omit [Fintype V] [DecidableEq V] in
lemma hasEdge.adj (h : C.hasEdge a b) : G.Adj a b := by
  obtain ⟨i,hi,(⟨rfl,rfl⟩|⟨rfl,rfl⟩)⟩ := h
  · exact C.edge i hi
  · exact (C.edge i hi).symm

lemma shared_subset (h : ¬ Nonempty (Theta G)) (hc : C.hasEdge a b) (hd : D.hasEdge a b) :
    D.verts ⊆ C.verts := by
  obtain ⟨i,hi,he⟩ := hd
  let E := D.rotate i hi
  have he₀ : E.vertex 0 = D.vertex i := D.rotate_zero hi
  have he₁ : E.vertex 1 = D.vertex (right D.n i) := by
    change D.vertex (turn D.n i 1) = _
    have hh := turn_right hi D.zero_lt
    rw [D.next_zero,show turn D.n i 0 = i by simp [turn,hi]] at hh
    rw [hh]
  have he' : E.vertex 0 ∈ C.verts ∧ E.vertex 1 ∈ C.verts := by
    rw [he₀,he₁]
    rcases he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨hc.mem,hc.snd⟩
    · exact ⟨hc.snd,hc.mem⟩
  by_contra hn
  exact h (outside_theta (D:=E) he'.1 he'.2 (by rwa [show E.verts = D.verts from D.rotate_verts hi]))

lemma shared_edges (h : ¬ Nonempty (Theta G)) (hc : C.hasEdge a b) (hd : D.hasEdge a b)
    {x y : V} (he : D.hasEdge x y) : C.hasEdge x y := by
  by_contra hn
  have hs := shared_subset h hc hd
  apply h
  apply C.ear (hs he.mem) (hs he.snd) he.adj.ne (Spine.direct he.adj) _ (.inr hn)
  rintro v ⟨i,hi,hk,_⟩
  change i < 1 at hk
  omega

end Ring

/-- Every noncactus has a theta subgraph, including the chord case. -/
theorem edge_cactus_of_no_theta (h : ¬ Nonempty (Theta G)) : EdgeCactus G := by
  classical
  rintro C D ⟨x,y,hc,hd⟩ a b
  exact ⟨Ring.shared_edges h hd hc,Ring.shared_edges h hc hd⟩

end Equality
