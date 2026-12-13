module
public import GapOrder
public import GapLedger

@[expose] public section
namespace Gap
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable {S O B T : Finset V} {d : ℕ} {x : V}

def Color (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Prop :=
  (∀ v ∈ U, 2 ≤ G.degree v) ∧ ∀ v ∈ U, ∀ u ∈ U, ¬ G.Adj v u

lemma Color.insert_color {U : Finset V} (h : Color G U) (hg : 2 ≤ G.degree x)
    (hz : inside G U x = 0) : Color G (insert x U) := by
  constructor
  · intro v hv
    exact (mem_insert.mp hv).elim (fun a => a.symm ▸ hg) (h.1 v)
  · intro v hv u hu
    rcases mem_insert.mp hv with rfl|hv' <;> rcases mem_insert.mp hu with rfl|hu'
    · exact G.loopless.irrefl _
    · exact inside_zero hz hu'
    · exact fun a => inside_zero hz hv' a.symm
    · exact h.2 _ hv' _ hu'

def Paired (G : SimpleGraph V) [DecidableRel G.Adj] (S A B : Finset V) : Prop :=
  A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧ Color G A ∧ Color G B ∧
  4*S.card ≤ 2*(A.card + B.card + tips G S + 1) + arcs G S

variable {A : Finset V}

lemma paired_step (h : Paired G S A B) (hx : x ∉ S)
    (hp : 0 < G.degree x) (hy : 0 < inside G S x ∨ S = ∅) :
    ∃ A' B', Paired G (insert x S) A' B' := by
  obtain ⟨ha,hb,hd,hca,hcb,hc⟩ := h
  have ha₀ : x ∉ A := fun hx' => hx (ha hx')
  have hb₀ : x ∉ B := fun hx' => hx (hb hx')
  have ha₁ : A ⊆ insert x S := fun _ hv => mem_insert_of_mem (ha hv)
  have hb₁ : B ⊆ insert x S := fun _ hv => mem_insert_of_mem (hb hv)
  have h₀ : S = ∅ → S.card = 0 := fun hh => card_eq_zero.mpr hh
  have h1 : 4*S.card + 2 ≤ 2*(A.card+B.card+tips G S+1) + arcs G S + 2*inside G S x := by
    rcases hy with hy|hy
    · omega
    · have := h₀ hy; omega
  by_cases hleaf : G.degree x = 1
  · refine ⟨A,B,ha₁,hb₁,hd,hca,hcb,?_⟩
    rw [card_insert_of_notMem hx,tips_insert G hx,arcs_insert G hx,ite_eq_left hleaf]
    omega
  by_cases ht : inside G A x = 0
  · refine ⟨insert x A,B,insert_subset_insert _ ha,hb₁,?_,hca.insert_color (by omega) ht,hcb,?_⟩
    · exact disjoint_left.mpr fun _ h1 h2 => (mem_insert.mp h1).elim (fun he => hb₀ (he ▸ h2))
        (fun h3 => disjoint_left.mp hd h3 h2)
    · rw [card_insert_of_notMem hx,card_insert_of_notMem ha₀,tips_insert G hx,arcs_insert G hx]
      omega
  by_cases ht' : inside G B x = 0
  · refine ⟨A,insert x B,ha₁,insert_subset_insert _ hb,?_,hca,hcb.insert_color (by omega) ht',?_⟩
    · exact disjoint_left.mpr fun _ h1 h2 => (mem_insert.mp h2).elim (fun he => ha₀ (he ▸ h1))
        (fun h3 => disjoint_left.mp hd h1 h3)
    · rw [card_insert_of_notMem hx,card_insert_of_notMem hb₀,tips_insert G hx,arcs_insert G hx]
      omega
  have h2 := inside_mono (G:=G) (union_subset ha hb) x
  rw [inside_sum,sum_union hd,← inside_sum,← inside_sum] at h2
  refine ⟨A,B,ha₁,hb₁,hd,hca,hcb,?_⟩
  rw [card_insert_of_notMem hx,tips_insert G hx,arcs_insert G hx]
  omega

lemma paired_all (hG : G.Connected) (hn : 1 < Fintype.card V) :
    ∃ A B, Paired G univ A B := by
  suffices aux : ∀ S : Finset V, (∃ A B, Paired G S A B) → ∃ A B, Paired G univ A B by
    exact aux ∅ ⟨∅,∅,by simp [Paired,Color,arcs,tips]⟩
  intro S
  generalize hnum : Fintype.card V - S.card = k
  induction k using Nat.strong_induction_on generalizing S with
  | h k ih =>
  intro hs
  rcases hs with ⟨A,B,h⟩
  by_cases he : S = univ
  · exact ⟨A,B,he ▸ h⟩
  obtain ⟨v,hv⟩ : ∃ v, v ∉ S := by
    by_contra! hall
    exact he (eq_univ_of_forall hall)
  obtain ⟨x,hx,hy⟩ : ∃ x ∉ S, 0 < inside G S x ∨ S = ∅ := by
    by_cases hem : S = ∅
    · exact ⟨v,hv,.inr hem⟩
    obtain ⟨y,hy,z,hz,ha⟩ := crossing hG (nonempty_iff_ne_empty.mpr hem) ⟨v,hv⟩
    exact ⟨z,hz,.inl (card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,ha.symm⟩⟩)⟩
  apply ih (Fintype.card V - (insert x S).card) _ (insert x S) rfl
  · exact paired_step h hx (positive hG hn x) hy
  · have := card_le_univ (insert x S)
    rw [card_insert_of_notMem hx] at this ⊢
    omega

end Gap
