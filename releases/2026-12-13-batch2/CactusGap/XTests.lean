module
public import XExact
public import XRare
public import XDual

@[expose] public section
namespace CGap
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {z : ℕ} {L : ℕ → ℕ} {s d : ℕ}

def Tests (G : SimpleGraph V) [DecidableRel G.Adj] (z : ℕ) (L : ℕ → ℕ) : Prop :=
  (G.kDominationNumber 2 ≤ G.annihilationNumber + 1 ↔ z ≤ L 3 + 2) ∧
  (G.kDominationNumber 2 = G.annihilationNumber + 1 ↔
    z ≤ L 3 + 2 ∧ (L 3 ≤ z ∨ ∃ d, 2 ≤ d ∧ d ≤ Fintype.card V ∧ d ≠ 3 ∧ L d = 0)) ∧
  (L 3 + 3 ≤ z → G.kDominationNumber 2 =
    G.annihilationNumber + 1 + (z - L 3)/3) ∧
  G.kDominationNumber 2 ≤ G.annihilationNumber + 1 + z/3

lemma Paint.original (hc : SeparatedCycles G)
    (h : Paint G univ (fun _ => .two) z L) :
    ∃ p, p + G.kDominationNumber 2 = Fintype.card V ∧
      ∀ d, 2 ≤ d → (∑ v, min (G.degree v) d) + L d =
        G.edgeFinset.card + d*p + 1 + (if d=3 then z else 0) := by
  obtain ⟨p,hp,he⟩ := h.identity hc
  refine ⟨p,hp.optimal,?_⟩
  intro d hd
  specialize he d hd
  unfold weight faces at he
  simp only [charge,deg_univ,G.sum_degrees_eq_twice_card_edges] at he
  omega

lemma Paint.query (hc : SeparatedCycles G) (hG : G.Connected) (hn : 1 < Fintype.card V)
    (h : Paint G univ (fun _ => .two) z L) (s : ℕ) :
    G.annihilationNumber + s < G.kDominationNumber 2 ↔
      L 3 + 3*s ≤ z ∨ (s=0 ∧ ∃ d, 2 ≤ d ∧ d ≤ Fintype.card V ∧ d ≠ 3 ∧ L d = 0) := by
  obtain ⟨p,hp,he⟩ := h.original hc
  constructor
  · intro hg
    obtain ⟨d,hd,hu,hq⟩ := cap_of hG hn hp hg
    specialize he d hd
    rw [mul_add] at hq
    by_cases h3 : d=3
    · subst d
      rw [ite_eq_left rfl] at he
      exact Or.inl (by omega)
    · rw [ite_eq_right h3] at he
      have := Nat.mul_le_mul_right s hd
      exact Or.inr ⟨by omega,d,hd,hu,h3,by omega⟩
  · rintro (ha|⟨rfl,d,hd,hu,h3,hl⟩)
    · apply of_cap hp (d:=3)
      specialize he 3 (by decide)
      rw [ite_eq_left rfl] at he
      rw [mul_add]
      omega
    · apply of_cap hp (d:=d)
      specialize he d hd
      rw [ite_eq_right h3] at he
      rw [add_zero]
      omega

theorem Paint.test (hc : SeparatedCycles G) (hG : G.Connected) (hn : 1 < Fintype.card V)
    (h : Paint G univ (fun _ => .two) z L) : Tests G z L := by
  have hq := h.query hc hG hn
  have h1 : G.annihilationNumber + 1 < G.kDominationNumber 2 ↔ L 3 + 3 ≤ z := by
    simpa using hq 1
  have h0 : G.annihilationNumber < G.kDominationNumber 2 ↔
      L 3 ≤ z ∨ ∃ d, 2 ≤ d ∧ d ≤ Fintype.card V ∧ d ≠ 3 ∧ L d = 0 := by
    simpa using hq 0
  have hf (hz : L 3 + 3 ≤ z) :
      G.kDominationNumber 2 = G.annihilationNumber + 1 + (z - L 3)/3 := by
    have hl := (hq ((z - L 3)/3)).mpr (Or.inl (by omega))
    have hu : ¬ G.annihilationNumber + ((z-L 3)/3+1) < G.kDominationNumber 2 := by
      rw [hq]
      omega
    omega
  exact ⟨by omega,by rw [← h0]; omega,hf,by
    by_cases hle : L 3 + 3 ≤ z
    · have := hf hle; omega
    · omega⟩

theorem Paint.count (hc : SeparatedCycles G)
    (h : Paint G univ (fun _ => .two) z L) : z ≤ (rare G).card := by
  have hl := h.rare_le hc (fun _ _ h => False.elim (h rfl))
  exact hl.trans (card_le_card (filter_subset _ _))

end CGap
