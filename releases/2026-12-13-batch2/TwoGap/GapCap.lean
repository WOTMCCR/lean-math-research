module
public import GapKeep
public import GapOmit

@[expose] public section
namespace Gap
open Finset SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

variable {S O B T : Finset V} {d : ℕ} {x : V}


/-- Work in reverse along an arbitrary connected growth order. -/
lemma build (hG : G.Connected) (hd : 2 ≤ d) {R : Finset V} (hr : R.Nonempty) :
    Ready G d (univ \ R) := by
  generalize hnum : (univ \ R).card = k
  induction k using Nat.strong_induction_on generalizing R with
  | h k ih =>
    by_cases hk : k = 0
    · have he := card_eq_zero.mp (hnum.trans hk)
      rw [he]
      exact ⟨∅,∅,∅,by constructor <;> simp [excess]⟩
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (univ \ R).card by omega)
    obtain ⟨y,hy,z,hz,a⟩ := crossing hG hr ⟨v,(mem_sdiff.mp hv).2⟩
    let U := univ \ insert z R
    have hu : z ∉ U := by simp [U]
    have he : insert z U = univ \ R := by
      ext w
      by_cases hw : w = z <;> simp [U,hw,hz]
    have hc : U.card < k := by rw [← he,card_insert_of_notMem hu] at hnum;omega
    obtain ⟨O,B,T,H⟩ := ih U.card hc (show (insert z R).Nonempty from ⟨z,mem_insert_self _ _⟩) rfl
    have hnext : ∃ y ∉ U, G.Adj z y := ⟨y,by simp [U,hy],a.symm⟩
    rw [← he]
    by_cases ht : 0 < inside G T z ∨ inside G B z = 0
    · exact H.keep hd hu hnext ht
    exact H.omit_vertex hu hnext (by omega) (by omega)

lemma omit_le (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V}
    (hu : ∀ v ∈ U, 2 ≤ inside G (univ \ U) v) :
    G.kDominationNumber 2 + U.card ≤ Fintype.card V := by
  have hs : G.IsKDominating 2 (univ \ U) := by
    intro v hv
    exact hu v (by simpa using hv)
  have hle : G.kDominationNumber 2 ≤ (univ \ U).card :=
    Nat.sInf_le ⟨_,hs,rfl⟩
  rw [card_sdiff_of_subset (subset_univ U),card_univ] at hle
  have := card_le_univ U
  omega

lemma Ledger.finish (h : Ledger G d S O B T) (hd : 2 ≤ d)
    (hx : x ∉ S) (he : insert x S = univ) :
    Fintype.card V + d*G.kDominationNumber 2 ≤ d*Fintype.card V + excess G d univ + 2 := by
  have full (v : V) (hv : v ∈ B ∪ T) : G.Adj x v := by
    obtain ⟨y,hy,a⟩ := h.outside v hv
    have hxy : y = x := (mem_insert.mp (show y ∈ insert x S by rw [he]; simp)).resolve_right hy
    rwa [← hxy,G.adj_comm]
  have hb : inside G B x = B.card := by
    rw [inside,filter_true_of_mem (fun v hv => full v (mem_union_left _ hv))]
  have hc : B.card + T.card ≤ G.degree x := by
    have hdis : Disjoint B T := disjoint_left.mpr fun _ b t => (mem_sdiff.mp (h.bank b)).2 (h.temp t)
    rw [← card_union_of_disjoint hdis,← G.card_neighborFinset_eq_degree]
    exact card_le_card (fun v hv => (G.mem_neighborFinset x v).mpr (full v hv))
  have hbudget := h.cost
  have hn := congrArg Finset.card he
  rw [card_insert_of_notMem hx,card_univ] at hn
  rw [← he,excess_insert G d hx]
  by_cases hp : T.card = 0 ∧ 2 ≤ B.card
  · have hT := card_eq_zero.mp hp.1
    have hcost := omit_le G (U:=insert x O) (by
      rw [← he,outside_same hx]
      intro v hv
      rcases mem_insert.mp hv with rfl|hv
      · exact hp.2.trans (hb.ge.trans (inside_mono h.bank _))
      · simpa [hT] using h.cover v hv)
    rw [card_insert_of_notMem (show x ∉ O from fun z => hx (h.sub z))] at hcost
    have hm := Nat.mul_le_mul_left d hcost
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_one] at hm
    omega
  · have hcost := omit_le G (U:=O) (by
      rw [← he]
      intro v hv
      have hc' := h.keep_cover hx v hv
      have hm : v ∉ rest G x T := fun hv' =>
        (mem_filter.mp hv').2 (full v (mem_union_right _ (mem_filter.mp hv').1))
      simpa [hm] using hc')
    have hm := Nat.mul_le_mul_left d hcost
    rw [Nat.mul_add] at hm
    by_cases ht' : T.card = 0
    · omega
    · have ht'' := Nat.mul_le_mul_left (d-2) (show 1 ≤ T.card by omega)
      omega

theorem cap_bound (hG : G.Connected) (hd : 2 ≤ d) :
    Fintype.card V + d*G.kDominationNumber 2 ≤ d*Fintype.card V + excess G d univ + 2 := by
  obtain ⟨x⟩ := hG.nonempty
  obtain ⟨O,B,T,h⟩ := build hG hd (singleton_nonempty x)
  exact h.finish hd (x:=x) (by simp) (by ext v; by_cases hv : v = x <;> simp [hv])

end Gap
