module
public import ESmall
public import EFanPack

@[expose] public section
namespace Gap.Order
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

def permitted (n r : ℕ) : Prop := 18*r+2 ≤ n ∧ (r = 0 ∨ n ≠ 18*r+3)

def bump (n r : ℕ) : ℕ :=
  if (r=0 ∧ n=3) ∨ (1 ≤ r ∧ n = 18*r+4) then 1 else 0

def best (n : ℕ) : ℕ :=
  (n+16)/18 - if 21 ≤ n ∧ n%18=3 then 1 else 0

lemma permit_best {n r : ℕ} (hn : 2 ≤ n) : permitted n r ↔ 1+r ≤ best n := by
  unfold permitted best
  split <;> omega

lemma witness (n r : ℕ) (hf : permitted n r) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card+1=n+3*r+bump n r ∧
      G.kDominationNumber 2=G.annihilationNumber+1+r := by
  unfold permitted at hf
  by_cases hn : n=18*r+2
  · subst n
    obtain ⟨G,_,hG,hm,_,_,hg⟩ := realize r
    exact ⟨G,inferInstance,hG,by unfold bump;split <;> omega,hg⟩
  by_cases hs : n=18*r+3
  · obtain rfl : r=0 := by omega
    obtain rfl : n=3 := by omega
    obtain ⟨G,_,hG,hm,hg⟩ := Tip.base_three
    exact ⟨G,inferInstance,hG,by unfold bump;split <;> omega,hg⟩
  by_cases ht : n=18*r+4
  · by_cases hr : r = 0
    · subst r
      obtain rfl : n=4 := by omega
      obtain ⟨G,_,hG,hm,hg⟩ := path_four
      exact ⟨G,inferInstance,hG,by unfold bump;split <;> omega,hg⟩
    obtain ⟨G,_,hG,hm,hg⟩ := Tip.padding n r ht.ge
    exact ⟨G,inferInstance,hG,by unfold bump;split <;> omega,hg⟩
  obtain ⟨G,_,hG,hm,hg⟩ := Fan.padding n r (by omega)
  exact ⟨G,inferInstance,hG,by unfold bump;split <;> omega,hg⟩

variable [Fintype V]

theorem needed (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {r : ℕ}
    (hg : G.annihilationNumber+1+r ≤ G.kDominationNumber 2) :
    permitted (Fintype.card V) r ∧
      Fintype.card V+3*r+bump (Fintype.card V) r ≤ G.edgeFinset.card+1 := by
  have hh := cost hG hn hg
  have hc : Fintype.card V ≤ G.edgeFinset.card+1 := by
    obtain ⟨A,B,_,_,hd,hA,hB,ha⟩ := paired_all hG hn
    have hj : Disjoint (A ∪ B) (leaves G) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      have ht : G.degree x = 1 := (mem_filter.mp hx').2
      have hf : 2 ≤ G.degree x := (mem_union.mp hx).elim (hA.1 x) (hB.1 x)
      omega
    have hh' := card_le_univ (A ∪ B ∪ leaves G)
    rw [card_union_of_disjoint hj,card_union_of_disjoint hd] at hh'
    rw [arcs_univ,card_univ,show tips G univ = (leaves G).card from rfl] at ha
    omega
  refine ⟨⟨hh.1,?_⟩,?_⟩
  · by_cases hr : r=0
    · exact Or.inl hr
    right
    intro he
    have := Three.exceptional hG (r:=r) (by omega) he
    omega
  · unfold bump
    split
    · rename_i h
      rcases h with ⟨rfl,he⟩|⟨hr,he⟩
      · have := tiny_edges hG he (by omega)
        omega
      · have := second_step hG hr he hg
        omega
    · omega

theorem final_bound (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    G.kDominationNumber 2 ≤ G.annihilationNumber + best (Fintype.card V) := by
  by_cases hh : G.kDominationNumber 2 ≤ G.annihilationNumber
  · omega
  let r := G.kDominationNumber 2 - G.annihilationNumber - 1
  have hp := (needed hG hn (r:=r) (by unfold r;omega)).1
  have := (permit_best hn).mp hp
  unfold r at this
  omega

theorem optimum (n : ℕ) (hn : 2 ≤ n) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.kDominationNumber 2 = G.annihilationNumber + best n := by
  have hp := (permit_best (r:=0) hn).mp (by unfold permitted;omega)
  obtain ⟨G,_,hc,_,hg⟩ := witness n (best n-1) ((permit_best hn).mpr (by omega))
  exact ⟨G,inferInstance,hc,by omega⟩

theorem landscape (n M C r : ℕ) (hn : 2 ≤ n) :
    (∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.edgeFinset.card ≤ M ∧ G.edgeFinset.card + 1 - n ≤ C ∧
      G.annihilationNumber+1+r ≤ G.kDominationNumber 2) ↔
    permitted n r ∧ n+3*r+bump n r ≤ M+1 ∧ 3*r+bump n r ≤ C := by
  constructor
  · rintro ⟨G,_,hG,hm,hc,hg⟩
    have hh := needed hG (by rw [Fintype.card_fin];exact hn) hg
    rw [Fintype.card_fin] at hh
    exact ⟨hh.1,by omega,by omega⟩
  · rintro ⟨hf,hm,hc⟩
    obtain ⟨G,_,hG,he,hg⟩ := witness n r hf
    exact ⟨G,inferInstance,hG,by omega,by omega,hg.ge⟩

end Gap.Order
