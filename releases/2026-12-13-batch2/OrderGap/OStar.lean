module
public import OCluster

@[expose] public section
namespace Gap.Order.Mid
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {n : ℕ}

structure Star (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ)
    (S A T R : Finset V) : Prop where
  part : A ⊆ T
  sub : T ⊆ S
  rest : R = S \ T
  card : A.card = 3
  payT : bill (wt 4) k T = 208
  degA : ∀ v ∈ A, k v = 4
  marks : ∀ v ∈ R, 0 < inside G A v → 4 ≤ k v
  tot : edgesBetween G T S = 12
  outer : edgesBetween G T R = edgesBetween G A R
  count : arcs G A + edgesBetween G A R = 6
  safe : ∀ v ∈ A, inside G A v + inside G R v + 2 ≤ k v

lemma Center.star (hc : Center G k S x) : ∃ A T R, Star G k S A T R := by
  let A := hood G S x
  let T := insert x A
  let R := S \ T
  have ha : A ⊆ S := hood_sub _ _ _
  have hx : x ∉ A := self_not_hood _ _ _
  have ht := insert_subset hc.mem ha
  have hw : A.card = 3 := hc.full.2
  have hm : edgesBetween G A S = 9 := by
    have he : edgesBetween G A S = ∑ _v ∈ A, 3 :=
      sum_congr rfl fun v hv => (hc.around v hv).2
    rw [he,sum_const,smul_eq_mul,hw]
  have he : edgesBetween G T S = 12 := by
    rw [edges_insert _ hx,hc.full.2,hm]
  have ho : edgesBetween G T R = edgesBetween G A R := by
    rw [edges_insert _ hx,hood_closed,zero_add]
  have hsafe : ∀ v ∈ A, inside G A v + inside G R v + 2 ≤ k v := by
    intro v hv
    have hg := hc.around v hv
    have h := Three.leave_one ht (subset_insert _ _) (mem_insert_self _ _) hx (in_hood.mp hv).2.symm
    change inside G A v + inside G R v + 1 ≤ inside G S v at h
    rw [hg.1]; rw [hg.2] at h;omega
  refine ⟨A,T,R,subset_insert _ _,ht,rfl,hw,?_,fun v hv => (hc.around v hv).1,
    fun v hv => hc.far v (mem_sdiff.mp hv).1,he,ho,?_,hsafe⟩
  · have hw' : bill (wt 4) k A = ∑ _v ∈ A, (52:ℤ) := by
      apply sum_congr rfl
      intro v hv
      rw [(hc.around v hv).1]
      decide
    rw [bill_insert hx,hc.full.1,hw',sum_const,nsmul_eq_mul,hw];decide
  · have hsplit : edgesBetween G T S = arcs G T + edgesBetween G T R := edges_split _ ht
    rw [he,arcs_insert _ hx,ho] at hsplit
    have h3 : inside G A x = 3 := by
      rw [inside_of_all (fun _ hv => (in_hood.mp hv).2), hw]
    omega

lemma Star.fringe_data (st : Star G k S A T R) (hall : ∀ v ∈ S, 3 ≤ k v)
    :
    let F := fringe G k A R
    (∀ v ∈ F, k v = 4 ∧ inside G A v = 3) ∧ 3 * F.card ≤ edgesBetween G A R ∧
      edgesBetween G A F = 3 * F.card := by
  let F := fringe G k A R
  have hf : F ⊆ R := filter_subset _ _
  have hr : R ⊆ S := by rw [st.rest];exact sdiff_subset
  have hh (v : V) (hm : v ∈ F) : k v = 4 ∧ inside G A v = 3 := by
    have h₁ := (in_fringe.mp hm).2
    have h₂ := hall v (hr (hf hm))
    have h₃ := inside_le_card G A v
    rw [st.card] at h₃
    have h₄ := st.marks v (hf hm) (by omega)
    omega
  have he : edgesBetween G A F = 3 * F.card := by
    rw [edges_comm]
    have h₁ : edgesBetween G F A = ∑ _v ∈ F, 3 := sum_congr rfl fun v hm => (hh v hm).2
    rw [h₁,sum_const,smul_eq_mul,Nat.mul_comm]
  have hle : edgesBetween G A F ≤ edgesBetween G A R := sum_le_sum fun v _ => inside_mono hf v
  exact ⟨hh,he ▸ hle,he⟩

end Gap.Order.Mid
