module
public import DegreeShape

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
  [DecidableRel G.Adj]

omit [DecidableEq V] in
lemma two_count_budget (hg : G.Connected) (hn : 1 < Fintype.card V) :
    3*Fintype.card V ≤ 2*G.edgeFinset.card + 2*(leaves G).card +
      (univ.filter (fun x => G.degree x = 2)).card := by
  have hs : ∑ _x : V, (3:ℕ) ≤ ∑ x : V, (G.degree x +
      2*(if G.degree x = 1 then 1 else 0) + if G.degree x = 2 then 1 else 0) := by
    refine sum_le_sum ?_
    intro x _
    have := positive hg hn x
    split_ifs <;> omega
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,G.sum_degrees_eq_twice_card_edges,
    sum_boole,sum_boole,sum_const,smul_eq_mul,card_univ] at hs
  unfold leaves
  simpa [mul_comm] using hs

theorem sharp_twos (hg : G.Connected) (hn : 3 < Fintype.card V)
    (he : G.totalDominationNumber = G.annihilationNumber + 1) :
    4 ≤ (univ.filter (fun x => G.degree x = 2)).card ∧
    (leaves G).card + 3*(G.edgeFinset.card+1-Fintype.card V) + 2 ≤
      (univ.filter (fun x => G.degree x = 2)).card := by
  have hs := two_count_budget hg (by omega)
  rcases sharp_shape hg (by omega) he with ⟨ha,hb,hc⟩|⟨ha,hb,hc,hd,_⟩|⟨r,d,ha,hb,hc,_⟩
    <;> constructor <;> omega

theorem sharp_density (hg : G.Connected) (hn : 10 < Fintype.card V)
    (he : G.totalDominationNumber = G.annihilationNumber + 1) :
    3*(leaves G).card + 7*(G.edgeFinset.card+1-Fintype.card V) ≤ Fintype.card V := by
  rcases sharp_shape hg (by omega) he with ⟨ha,hb,hc⟩|⟨ha,hb,hc,hd,_⟩|⟨r,d,ha,hb,hc,_⟩
    <;> omega

theorem sharp_orders (hg : G.Connected) (hn : 2 < Fintype.card V)
    (he : G.totalDominationNumber = G.annihilationNumber + 1) :
    Fintype.card V ≠ 4 ∧ Fintype.card V ≠ 8 := by
  rcases sharp_shape hg hn he with ⟨ha,hb,hc⟩|⟨ha,hb,hc,hd,_⟩|⟨r,d,ha,hb,hc,_⟩
    <;> constructor <;> omega

/-- Written on the Wall II, conjecture 299, registered 1 March 2007. -/
theorem conjecture299 (hg : G.Connected) (hn : 2 < Fintype.card V) :
    G.totalDominationNumber ≤ G.annihilationNumber +
      (univ.filter (fun x => G.degree x = 2)).card := by
  have hp := plus_one hg hn
  by_cases he : G.totalDominationNumber = G.annihilationNumber + 1
  · by_cases h3 : 3 < Fintype.card V
    · have := (sharp_twos hg h3 he).1
      omega
    have hs := two_count_budget hg (by omega)
    rcases sharp_shape hg hn he with ⟨ha,hb,hc⟩|⟨ha,hb,hc,hd,_⟩|⟨r,d,ha,hb,hc,_⟩
      <;> omega
  · omega

end Equality
