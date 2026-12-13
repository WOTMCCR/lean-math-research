module
public import GraphTools

@[expose] public section

namespace Total
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S A B : Finset V} {v : V} {c : ℕ}

def inside (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) : ℕ :=
  (S.filter (G.Adj v)).card

def arcs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ v ∈ S, inside G S v

def tips (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  (S.filter (fun v => G.degree v = 1)).card

omit [Fintype V] [DecidableEq V] in
lemma inside_sum (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (u : V) :
    inside G U u = ∑ x ∈ U, if G.Adj u x then (1:ℕ) else 0 := by
  simp [inside,sum_boole]

omit [Fintype V] in
lemma inside_insert (G : SimpleGraph V) [DecidableRel G.Adj] (hv : v ∉ S) (x : V) :
    inside G (insert v S) x = (if G.Adj v x then 1 else 0) + inside G S x := by
  rw [inside_sum,sum_insert hv,inside_sum]
  simp only [G.adj_comm x v]

omit [Fintype V] in
lemma arcs_insert (G : SimpleGraph V) [DecidableRel G.Adj] (hv : v ∉ S) :
    arcs G (insert v S) = arcs G S + 2*inside G S v := by
  unfold arcs
  rw [sum_insert hv,inside_insert _ hv]
  simp_rw [inside_insert G hv]
  rw [sum_add_distrib,← inside_sum]
  simp only [G.loopless.irrefl v,ite_false]
  omega

lemma tips_insert (G : SimpleGraph V) [DecidableRel G.Adj] (hv : v ∉ S) :
    tips G (insert v S) = tips G S + if G.degree v = 1 then 1 else 0 := by
  unfold tips
  rw [filter_insert]
  by_cases h : G.degree v = 1
  · simp [h,card_insert_of_notMem,hv]
  · simp [h]

omit [DecidableEq V] in
lemma inside_full (h : ∀ x, G.Adj v x → x ∈ S) :
    inside G S v = G.degree v := by
  have he : S.filter (G.Adj v) = G.neighborFinset v := by
    ext x
    simp only [mem_filter,mem_neighborFinset]
    exact ⟨And.right,fun hx => ⟨h x hx,hx⟩⟩
  rw [inside,he,G.card_neighborFinset_eq_degree]

omit [DecidableEq V] in
lemma arcs_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    arcs G univ = 2*G.edgeFinset.card := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  exact sum_congr rfl (fun v _ => inside_full fun x _ => mem_univ x)

def Sees (G : SimpleGraph V) (A : Finset V) (v : V) : Prop :=
  ∃ w ∈ A, G.Adj v w

def Covers (G : SimpleGraph V) (A S : Finset V) : Prop :=
  ∀ v ∈ S, Sees G A v

def Promise (G : SimpleGraph V) (B S : Finset V) : Prop :=
  Covers G B S ∨ ∃ v ∉ S, Sees G S v ∧ Covers G (insert v B) S

def State (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℕ)
    (S : Finset V) : Prop :=
  ∃ A B : Finset V, A ∪ B = S ∧
    2*(A.card+B.card) ≤ arcs G S + 2*(tips G S+c) ∧ Covers G A S ∧ Promise G B S

omit [Fintype V] [DecidableRel G.Adj] in
lemma covers_insert (h : Covers G A S) (v : V) : Covers G (insert v A) S := by
  intro x hx
  obtain ⟨w,hw,ha⟩ := h x hx
  exact ⟨w,mem_insert_of_mem hw,ha⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma covers_extend (h : Covers G A S) (hv : Sees G A v) : Covers G A (insert v S) := by
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact hv
  · exact h _ hx

lemma grow_ready (hv : v ∉ S) (hadj : Sees G S v) (hu : A ∪ B = insert v S)
    (hc : 2*(A.card+B.card) ≤ arcs G S + 2*(tips G S+c) + 2)
    (ha : Covers G A (insert v S)) (hb : Covers G B S) :
    State G c (insert v S) := by
  obtain ⟨x,hx,hvx⟩ := hadj
  have h₁ : 0 < inside G S v := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hvx⟩⟩
  have h₂ := arcs_insert G hv
  have h₃ := tips_insert G hv
  by_cases hz : ∃ z ∉ S, G.Adj v z
  · obtain ⟨z,hz,hvz⟩ := hz
    refine ⟨A,B,hu,by omega,ha,.inr ⟨z,?_,?_,?_⟩⟩
    · simp [hvz.ne.symm,hz]
    · exact ⟨v,mem_insert_self _ _,hvz.symm⟩
    · exact covers_extend (covers_insert hb z) ⟨z,mem_insert_self _ _,hvz⟩
  push Not at hz
  have he := inside_full (G:=G) (v:=v) (S:=S) (fun w hw => by_contra fun hn => hz w hn hw)
  refine ⟨A,insert x B,?_,?_,ha,.inl ?_⟩
  · rw [union_insert,hu,insert_eq_of_mem (mem_insert_of_mem hx)]
  · have := card_insert_le x B
    split at h₃ <;> omega
  · exact covers_extend (covers_insert hb x) ⟨x,mem_insert_self _ _,hvx⟩

lemma grow (hG : G.Connected) (hne : S.Nonempty) (ht : State G c S)
    (hpr : ∃ v, v ∉ S) : ∃ v ∉ S, State G c (insert v S) := by
  obtain ⟨A,B,hu,hc,ha,hb⟩ := ht
  have hv : ∃ v ∉ S, Sees G S v ∧ Covers G (insert v B) S := by
    rcases hb with hb | hb
    · obtain ⟨x,hx,v,hv,ha⟩ := crossing hG hne hpr
      exact ⟨v,hv,⟨x,hx,ha.symm⟩,covers_insert hb v⟩
    · exact hb
  obtain ⟨v,hv,hsees,hb'⟩ := hv
  refine ⟨v,hv,?_⟩
  have hcard := card_insert_le v B
  have he : A ∪ insert v B = insert v S := by rw [union_insert,hu]
  obtain ⟨x,hx,hadj⟩ := hsees
  have he' : Sees G S v := ⟨x,hx,hadj⟩
  rw [← hu] at hx
  rcases mem_union.mp hx with hx | hx
  · exact grow_ready hv he' he (by omega) (covers_extend ha ⟨x,hx,hadj⟩) hb'
  · rw [union_comm] at he
    exact grow_ready hv he' he (by omega)
      (covers_extend hb' ⟨x,mem_insert_of_mem hx,hadj⟩) ha

end Total
