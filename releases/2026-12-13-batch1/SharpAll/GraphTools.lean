module
public import TotalDomain
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Total
open Finset SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

lemma walk_crossing {x y : V} (p : G.Walk x y) (S : Finset V) (hx : x ∈ S) (hy : y ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b c h p ih =>
    by_cases hb : b ∈ S
    · exact ih hb hy
    · exact ⟨a,hx,b,hb,h⟩

lemma crossing (hG : G.Connected) {S : Finset V} (hne : S.Nonempty) (hpr : ∃ v, v ∉ S) :
    ∃ u ∈ S, ∃ v ∉ S, G.Adj u v := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨y,hy⟩ := hpr
  obtain ⟨p⟩ := hG.preconnected x y
  exact walk_crossing p S hx hy

variable [Fintype V] [DecidableRel G.Adj]

lemma positive (hG : G.Connected) (hn : 1 < Fintype.card V) (v : V) : 0 < G.degree v := by
  let _ : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  exact hG.preconnected.degree_pos_of_nontrivial v

lemma leaf_unique {x y z : V} (h : G.degree x = 1) (hy : G.Adj x y) (hz : G.Adj x z) :
    y = z := by
  have h₁ : (G.neighborFinset x).card ≤ 1 := by rw [G.card_neighborFinset_eq_degree,h]
  exact card_le_one.mp h₁ y ((G.mem_neighborFinset x y).mpr hy)
    z ((G.mem_neighborFinset x z).mpr hz)

lemma no_double_leaf (hG : G.Connected) (hn : 2 < Fintype.card V)
    {x y : V} (h : G.Adj x y) (hx : G.degree x = 1) : 2 ≤ G.degree y := by
  classical
  by_contra! hy
  have hp := positive hG (by omega) y
  have hy' : G.degree y = 1 := by omega
  let S : Finset V := {x,y}
  have hs : S.card = 2 := by simp [S,h.ne]
  obtain ⟨v,_,hv⟩ := exists_mem_notMem_of_card_lt_card
    (show S.card < (univ : Finset V).card by simpa [hs] using hn)
  obtain ⟨a,ha,b,hb,hab⟩ := crossing hG
    (show S.Nonempty from ⟨x,by simp [S]⟩) ⟨v,hv⟩
  simp only [S,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl | rfl
  · exact hb (.inr (leaf_unique hx hab h))
  · exact hb (.inl (leaf_unique hy' hab h.symm))

lemma high_vertex (hG : G.Connected) (hn : 2 < Fintype.card V) : ∃ v, 2 ≤ G.degree v := by
  obtain ⟨x⟩ := hG.nonempty
  have hx := positive hG (by omega) x
  obtain ⟨y,hy⟩ := (G.degree_pos_iff_exists_adj _).mp hx
  by_cases h : G.degree x = 1
  · exact ⟨y,no_double_leaf hG hn hy h⟩
  · exact ⟨x,by omega⟩

def weight (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : ℕ :=
  if G.degree v = 1 then 5 else if G.degree v = 2 then 4 else 3

lemma weight_ge (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : 3 ≤ weight G v := by
  unfold weight; split_ifs <;> omega

def leaves (G : SimpleGraph V) [DecidableRel G.Adj] : Finset V :=
  univ.filter (fun v => G.degree v = 1)

lemma weight_total (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v, weight G v = 3*Fintype.card V + 2*(leaves G).card +
      (univ.filter fun v => G.degree v = 2).card := by
  calc
    _ = ∑ v : V, (3 + 2 * (if G.degree v = 1 then (1:ℕ) else 0) +
        (if G.degree v = 2 then 1 else 0)) := by
      apply sum_congr rfl
      intro v hv
      unfold weight
      split_ifs <;> omega
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_boole,sum_boole]
      simp [leaves,Nat.mul_comm]

omit [Fintype V] [DecidableRel G.Adj] in
lemma domination_le {D : Finset V} (h : ∀ v, ∃ w ∈ D, G.Adj v w) :
    G.totalDominationNumber ≤ D.card :=
  Nat.sInf_le ⟨D,⟨h,rfl⟩⟩

lemma domination_le_card (hG : G.Connected) (hn : 1 < Fintype.card V) :
    G.totalDominationNumber ≤ Fintype.card V := by
  rw [← card_univ]
  apply domination_le
  intro v
  obtain ⟨w,hw⟩ := (G.degree_pos_iff_exists_adj v).mp (positive hG hn v)
  exact ⟨w,mem_univ _,hw⟩

end Total
