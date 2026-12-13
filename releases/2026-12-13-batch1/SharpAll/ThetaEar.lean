module
public import ThetaGeometry
public import CactusEdges

@[expose] public section

namespace Equality
open Finset SimpleGraph Total
variable {V : Type*} {G : SimpleGraph V} [Fintype V]
  {C : Ring G} {a b z : V} {i j : ℕ}

def Spine.direct (h : G.Adj a b) : Spine G univ a b where
  k := 1
  val i := if i = 0 then a else b
  start := rfl
  last := rfl
  mem := fun _ _ => mem_univ _
  inj := by
    intro i hi j hj he
    have hn := h.ne
    split_ifs at he <;> first | omega | exact (hn he).elim | exact (hn he.symm).elim
  edge := by
    intro i hi
    rw [show i = 0 by omega]
    exact h

namespace Ring

def forward (C : Ring G) (hj : j < C.n) :
    Spine G univ (C.vertex 0) (C.vertex j) where
  k := j
  val := C.vertex
  start := rfl
  last := rfl
  mem := fun _ _ => mem_univ _
  inj := fun a ha b hb e => C.inj a (by omega) b (by omega) e
  edge := by
    intro i hi
    have h := C.edge i (by omega)
    rwa [show right C.n i = i+1 by unfold right;split <;> omega] at h

def backIndex (n i : ℕ) := if i = 0 then 0 else n-i

omit [Fintype V] in
lemma back_lt (hi : i < C.n) : backIndex C.n i < C.n := by
  unfold backIndex;split <;> omega

def backward (C : Ring G) (hp : 0 < j) (hj : j < C.n) :
    Spine G univ (C.vertex 0) (C.vertex j) where
  k := C.n - j
  val i := C.vertex (backIndex C.n i)
  start := rfl
  last := by
    apply congrArg
    unfold backIndex;split <;> omega
  mem := fun _ _ => mem_univ _
  inj := by
    intro a ha b hb e
    have := C.inj _ (back_lt (C:=C) (i:=a) (by omega)) _
      (back_lt (C:=C) (i:=b) (by omega)) e
    unfold backIndex at this
    split_ifs at this <;> omega
  edge := by
    intro i hi
    have h := C.prev (back_lt (C:=C) (i:=i) (by omega))
    rwa [show left C.n (backIndex C.n i) = backIndex C.n (i+1) by
      by_cases hi0 : i = 0
      · subst i;simp [backIndex,left]
      · have hi' : i < C.n := lt_of_lt_of_le hi (Nat.sub_le _ _)
        simp [backIndex,left,hi0,Nat.sub_ne_zero_of_lt hi',Nat.sub_sub]] at h

lemma arcs_apart (hp : 0 < j) (hj : j < C.n) (h : (C.forward hj).Internal z)
    (h' : (C.backward hp hj).Internal z) : False := by
  obtain ⟨u,_,hu,rfl⟩ := h
  obtain ⟨v,hv,hv',he⟩ := h'
  change u < j at hu
  change v < C.n-j at hv'
  have := C.inj _ (back_lt (C:=C) (i:=v) (by omega)) u (by omega) he
  unfold backIndex at this
  split at this <;> omega

variable [DecidableEq V]

lemma with_third (hp : 0 < j) (hj : j < C.n)
    (P : Spine G univ (C.vertex 0) (C.vertex j))
    (hP : ∀ v, P.Internal v → v ∉ C.verts)
    (ha : 3 ≤ j + P.k) (hb : 3 ≤ C.n-j + P.k) : Nonempty (Theta G) := by
  let f := fun p : Fin 3 => if p = 0 then C.forward hj
    else if p = 1 then C.backward hp hj else P
  have haf (z : V) (h : (C.forward hj).Internal z) (h' : P.Internal z) : False := by
    obtain ⟨i,_,hi,rfl⟩ := h
    change i < j at hi
    exact hP _ h' (C.mem (lt_trans hi hj))
  have hab (z : V) (h : (C.backward hp hj).Internal z) (h' : P.Internal z) : False := by
    obtain ⟨i,_,hi,rfl⟩ := h
    change i < C.n-j at hi
    exact hP _ h' (C.mem (back_lt (C:=C) (i:=i) (by omega)))
  have hsum : 3 ≤ (C.forward hj).k + (C.backward hp hj).k := by
    change 3 ≤ j + (C.n-j)
    have := C.size
    omega
  refine ⟨⟨_,_,C.ne C.zero_lt hj (by omega),f,?_,?_⟩⟩
  · intro p q hn v h h'
    rcases Theta.cases3 p with rfl|rfl|rfl <;> rcases Theta.cases3 q with rfl|rfl|rfl
    · exact hn rfl
    · exact arcs_apart hp hj h h'
    · exact haf _ h h'
    · exact arcs_apart hp hj h' h
    · exact hn rfl
    · exact hab _ h h'
    · exact haf _ h' h
    · exact hab _ h' h
    · exact hn rfl
  · intro p q hn
    rcases Theta.cases3 p with rfl|rfl|rfl <;> rcases Theta.cases3 q with rfl|rfl|rfl
    · exact (hn rfl).elim
    · exact hsum
    · exact ha
    · rw [Nat.add_comm];exact hsum
    · exact (hn rfl).elim
    · exact hb
    · rw [Nat.add_comm];exact ha
    · rw [Nat.add_comm];exact hb
    · exact (hn rfl).elim

lemma ear_zero (hp : 0 < j) (hj : j < C.n)
    (P : Spine G univ (C.vertex 0) (C.vertex j))
    (hP : ∀ v, P.Internal v → v ∉ C.verts)
    (h : 1 < P.k ∨ ¬ C.hasEdge (C.vertex 0) (C.vertex j)) :
    Nonempty (Theta G) := by
  have hn := P.nonzero (C.ne C.zero_lt hj (by omega))
  rcases h with h | h
  · exact with_third hp hj P hP (by omega) (by omega)
  have h₁ : j ≠ 1 := fun e => h (by rw [e]; exact C.has_first)
  have h₂ : j+1 ≠ C.n := by
    intro he
    exact h ⟨j,hj,.inr ⟨rfl,by rw [show right C.n j = 0 by unfold right;split <;> omega]⟩⟩
  exact with_third hp hj P hP (by omega) (by omega)

omit [Fintype V] [DecidableEq V] in
lemma rotate_hasEdge (hi : i < C.n) (h : (C.rotate i hi).hasEdge a b) :
    C.hasEdge a b := by
  obtain ⟨u,hu,he⟩ := h
  refine ⟨_,turn_lt (n:=C.n) hi hu,?_⟩
  change u < C.n at hu
  rw [← turn_right hi hu]
  exact he

lemma ear (C : Ring G) (ha : a ∈ C.verts) (hb : b ∈ C.verts)
    (hne : a ≠ b) (P : Spine G univ a b) (hP : ∀ v, P.Internal v → v ∉ C.verts)
    (h : 1 < P.k ∨ ¬ C.hasEdge a b) : Nonempty (Theta G) := by
  obtain ⟨i,hi,rfl⟩ := C.from_mem ha
  obtain ⟨j,hj,rfl⟩ := C.from_mem hb
  obtain ⟨k,hk,he⟩ := turn_onto hi hj
  let D := C.rotate i hi
  have h₀ : D.vertex 0 = C.vertex i := C.rotate_zero hi
  have hk' : D.vertex k = C.vertex j := congrArg C.vertex he
  have hp : 0 < k := by
    by_contra hh
    rw [show k = 0 by omega,h₀] at hk'
    exact hne hk'
  let Q : Spine G univ (D.vertex 0) (D.vertex k) :=
    ⟨P.k,P.val,P.start.trans h₀.symm,P.last.trans hk'.symm,P.mem,P.inj,P.edge⟩
  apply ear_zero (C:=D) hp hk Q
  · intro v hv
    have hh := hP v hv
    rwa [show D.verts = C.verts from C.rotate_verts hi]
  · rcases h with h|h
    · exact .inl h
    · right
      rw [h₀,hk']
      exact fun e => h (rotate_hasEdge hi e)

end Ring
end Equality
