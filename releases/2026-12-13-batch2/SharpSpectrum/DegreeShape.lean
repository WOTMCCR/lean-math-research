module
public import CactusStats
public import AllGraphs

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

/-- Feasible degree profiles of sharp connected graphs of order at least
three. Inputs are order, degree sum, number of ones and number of threes. -/
def DegreeShape (n s l t : ℕ) : Prop :=
  (s = 2*n ∧ l = 0 ∧ n%4 ≠ 0) ∨
  (s = 2*n+2 ∧ l = 0 ∧ n%4 = 2 ∧ 10 ≤ n ∧ t = 2) ∨
  ∃ r d : ℕ, s+2 = 2*(n+r) ∧ 2 ≤ l+r ∧ n = 3*l+7*r+4*d ∧ r ≤ t

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
  {U P : Finset V} {x y z : V} {C : Ring G}

omit [DecidableEq V] in
lemma base_degree_budget (ha : ∀ x ∈ U, Sees G U x) :
    2*U.card ≤ arcs G U + leafCount G U := by
  have hs : ∑ _x ∈ U, (2:ℕ) ≤
      ∑ x ∈ U, (inside G U x + if inside G U x = 1 then 1 else 0) := by
    refine sum_le_sum ?_
    intro x hx
    have := inside_pos (ha _ hx)
    split <;> omega
  rw [sum_add_distrib,← track_sum,sum_const,smul_eq_mul] at hs
  change 2*U.card ≤ (∑ x ∈ U, inside G U x) + track G U U
  omega

lemma cactus_shape (hg : SeparatedCycles G) (hc : CactusForm G U) (hn : 2 < U.card) :
    (arcs G U = 2*U.card ∧ leafCount G U = 0 ∧ U.card%4 ≠ 0) ∨
    ∃ r d : ℕ, arcs G U+2 = 2*(U.card+r) ∧ 2 ≤ leafCount G U+r ∧
      U.card = 3*leafCount G U+7*r+4*d ∧ r ≤ (U.filter (fun x => inside G U x = 3)).card := by
  induction hc with
  | @tree S hj hno P hp =>
    have he := tree_arcs hj hno
    have hl := base_degree_budget (fun _ hx => joined_adj hj (by omega) hx)
    have hsize := code_size hp
    have hpairs := leaf_pairs hj hn hp
    obtain ⟨k,hk⟩ := code_pairs hp
    exact .inr ⟨0,k-leafCount G S,by omega,by omega,by omega,Nat.zero_le _⟩
  | cycle C he hl =>
    rw [← he,C.card]
    have h₀ : leafCount G C.verts = 0 := by
      rw [leafCount,card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,hl⟩ := mem_filter.mp hx
      exact (mem_sdiff.mp (C.outside_leaf (Subset.refl _) hx hl)).2 hx
    have hb := C.budget_bare hg
    unfold budget at hb
    exact .inl ⟨by omega,h₀,hl⟩
  | @attach S C ht hl hrec ih =>
    have hs := Ring.prune_three ht
    have hb := Ring.budget_prune hg ht
    unfold budget at hb
    have hp := Ring.prune_size ht.1
    have hk := Ring.leafCount_prune hg ht
    have ht3 := Ring.threes_expand hg ht (regular_tips hrec hs)
    have hnC := C.size
    rcases ih hs with ⟨_,hz,_⟩ | ⟨r,d,he,hb',hq,hr⟩
    · omega
    exact .inr ⟨r+1,d+(C.n-6)/4,by omega,by omega,by omega,by omega⟩

variable [Fintype V]

omit [DecidableEq V] in
lemma degree_at (x : V) : inside G univ x = G.degree x :=
  inside_full fun _ _ => mem_univ _

omit [DecidableEq V] in
lemma leaves_at : leafCount G univ = (leaves G).card := by
  change (univ.filter (fun x => inside G univ x = 1)).card = _
  simp_rw [degree_at]
  rfl

lemma theta_shape (h : PureOneTheta G) :
    DegreeShape (Fintype.card V) (2*G.edgeFinset.card) (leaves G).card
      (univ.filter (fun x => G.degree x = 3)).card := by
  obtain ⟨T,hl,hv,hm⟩ := h
  have ht : T.verts = univ := eq_univ_iff_forall.mpr (fun v => Theta.mem_verts.mpr (hv v))
  have hsize := T.card
  rw [ht,card_univ] at hsize
  have hc : univ.filter (fun x => G.degree x = 3) = {T.a,T.b} := by
    ext x
    have he := T.exact_degree ht hm x
    rw [ht,degree_at,Theta.floorDeg] at he
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,he]
    by_cases ha : x = T.a
    · subst x;simp [T.ne]
    · by_cases hb : x = T.b
      · subst x;simp [T.ne.symm]
      · simp [ha,hb]
  have h₀ := hl 0
  have h₁ := hl 1
  have h₂ := hl 2
  have h₃ := T.simple 0 1 (by decide)
  have h₄ := T.simple 1 2 (by decide)
  have h₅ := T.simple 0 2 (by decide)
  unfold Theta.size at hsize
  refine .inr (.inl ⟨by omega,T.no_leaf ht,by omega,?_,by rw [hc,card_pair T.ne]⟩)
  by_cases hp : (T.arm 0).k = 1
  · omega
  by_cases hq : (T.arm 1).k = 1 <;> omega

lemma sharp_shape (hg : G.Connected) (hn : 2 < Fintype.card V)
    (he : G.totalDominationNumber = G.annihilationNumber + 1) :
    DegreeShape (Fintype.card V) (2*G.edgeFinset.card) (leaves G).card
      (univ.filter (fun x => G.degree x = 3)).card := by
  rcases (all_graphs_iff hg (by omega)).mp he with ⟨hc,hf⟩|ht
  · have hs := cactus_shape (hc.separated hg) hf (by rwa [card_univ])
    simp only [arcs_univ,card_univ,leaves_at,degree_at] at hs
    exact Or.imp_right Or.inr hs
  · exact theta_shape ht

end Equality
