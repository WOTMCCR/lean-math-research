module
public import OUpper
public import GapDemand

@[expose] public section
namespace Gap.Order
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable [Fintype V]

theorem degree_capacity (hG : G.Connected) (hk : ∀ v, G.degree v ≤ k v) :
    ∃ U : Finset V, (∀ v ∈ U, (U.filter (G.Adj v)).card + 2 ≤ k v) ∧
      14*(univ.filter (fun v => 3 ≤ k v)).card +
      9*(univ.filter (fun v => k v = 2)).card +
      4*(univ.filter (fun v => k v ≤ 1)).card ≤
      4*G.edgeFinset.card + 18*U.card + 4 := by
  have hv : Valid G k univ := fun v _ => (actual_valid G univ v (mem_univ _)).trans (hk v)
  have hb := Three.bound (Tight.of_connected hG) hv
  obtain ⟨U,_,hf,hc⟩ := optimal G k univ
  refine ⟨U,hf,?_⟩
  have hh (v : V) (_ : v ∈ univ) : Three.wt (k v) =
      (if 3 ≤ k v then (14:ℤ) else 0) + (if k v = 2 then (9:ℤ) else 0) +
        (if k v ≤ 1 then (4:ℤ) else 0) := by
    unfold Three.wt;split_ifs <;> omega
  have he := sum_congr rfl hh
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
    sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at he
  unfold Three.val phi bill at hb
  rw [arcs_univ,he] at hb
  omega

theorem cost (hG : G.Connected) (hn : 1 < Fintype.card V) {r : ℕ}
    (hg : G.annihilationNumber + 1 + r ≤ G.kDominationNumber 2) :
    18*r+2 ≤ Fintype.card V ∧ 21*r+1 ≤ G.edgeFinset.card ∧
      3*r ≤ G.edgeFinset.card + 1 - Fintype.card V := by
  have h₁ := upper hG hn
  have h₂ := Gap.upper hG hn
  have h₃ : 1 ≤ G.edgeFinset.card := by
    have hp (v : V) (_ : v ∈ univ) : 1 ≤ G.degree v := positive hG hn v
    have hh := sum_le_sum hp
    rw [sum_const,card_univ,smul_eq_mul,G.sum_degrees_eq_twice_card_edges] at hh
    omega
  omega

theorem realize (r : ℕ) :
    ∃ (G : SimpleGraph (Fin (18*r+2))) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card = 21*r+1 ∧ G.kDominationNumber 2 = 12*r+2 ∧
      G.annihilationNumber = 11*r+1 ∧ G.kDominationNumber 2 = G.annihilationNumber + 1 + r := by
  have P (n : ℕ) (he : n = 6*(3*r)+2) :
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.Connected ∧ G.edgeFinset.card = 21*r+1 ∧ G.kDominationNumber 2 = 12*r+2 ∧
        G.annihilationNumber = 11*r+1 ∧ G.kDominationNumber 2 = G.annihilationNumber + 1 + r := by
    subst n
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := Chain.complete (3*r)
    exact ⟨Chain.graph (3*r),inferInstance,h₁,by omega,by omega,by omega,by omega⟩
  exact P _ (by omega)

theorem joint (N M C r : ℕ) :
    (∃ n : ℕ, 2 ≤ n ∧ n ≤ N ∧
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G.Connected ∧ G.edgeFinset.card ≤ M ∧ G.edgeFinset.card + 1 - n ≤ C ∧
        G.annihilationNumber + 1 + r ≤ G.kDominationNumber 2) ↔
    18*r+2 ≤ N ∧ 21*r+1 ≤ M ∧ 3*r ≤ C := by
  constructor
  · rintro ⟨n,hn,hN,H,_,hc,hm,hr,hg⟩
    have ht := cost hc (by rw [Fintype.card_fin];omega) hg
    rw [Fintype.card_fin] at ht
    omega
  · rintro ⟨hN,hM,hC⟩
    obtain ⟨H,_,hc,hm,_,_,he⟩ := realize r
    exact ⟨18*r+2,by omega,hN,H,inferInstance,hc,by omega,by omega,by omega⟩

end Gap.Order
