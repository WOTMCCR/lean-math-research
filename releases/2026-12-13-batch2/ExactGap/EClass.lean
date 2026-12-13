module
public import EDemand
public import EThreshold

@[expose] public section
namespace Gap.Order.Three
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {J L : Finset V} {n : ℕ}

variable [Fintype V]

theorem threshold (hG : G.Connected) {r : ℕ} (hr : 1 ≤ r)
    (hn : 2 ≤ Fintype.card V) (ho : Fintype.card V ≤ 18*r+3) :
    G.annihilationNumber+1+r ≤ G.kDominationNumber 2 ↔
    Fintype.card V = 18*r+2 ∧
    ∃ P : Finset (Finset V), P.card = 3*r ∧
      (∀ A ∈ P, A.card = 4 ∧ ∀ v ∈ A,
        G.degree v = 3 ∧ (A.filter (G.Adj v)).card = 2) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      (∀ v, (∀ A ∈ P, v ∉ A) → G.degree v = 1) := by
  constructor
  · intro hg
    obtain ⟨P,hp,hc⟩ := full_count (threshold_rigid hG hr hn ho hg) hG hn
    have := upper hG hn
    refine ⟨by omega,P,by omega,fun A hA => (hp.tile A hA).2,hp.dis,?_⟩
    intro v hv
    exact le_antisymm (hp.rest _ (mem_univ _) hv) (positive hG hn _)
  · rintro ⟨he,P,hc,ht,hd,hr'⟩
    have hp : Pattern G (fun v => G.degree v) univ P :=
      ⟨fun A hA => ⟨subset_univ _,ht A hA⟩,hd,fun v _ hv => (hr' v hv).le⟩
    exact hp.gap hG he hc

theorem exceptional (hG : G.Connected) {r : ℕ} (hr : 1 ≤ r)
    (hn : Fintype.card V = 18*r+3) :
    G.kDominationNumber 2 ≤ G.annihilationNumber+r := by
  have := threshold hG hr (by omega) hn.le
  omega

end Gap.Order.Three
