module
public import CactusForms

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]
  {U P Q : Finset V} {x y z : V}

lemma arcs_twice (G : SimpleGraph V) [DecidableRel G.Adj] (P : Finset V) :
    ∃ k, arcs G P = 2*k := by
  induction P using Finset.induction_on with
  | empty => exact ⟨0,by simp [arcs]⟩
  | @insert v S hv ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨k + inside G S v,by rw [arcs_insert _ hv,hk];omega⟩

omit [DecidableEq V] in
lemma one_at (hx : inside G U x = 1) (hy : y ∈ U) (hz : z ∈ U)
    (hyx : G.Adj x y) (hzx : G.Adj x z) : y = z :=
  card_le_one_iff.mp (show (U.filter (G.Adj x)).card ≤ 1 from hx.le)
    (mem_filter.mpr ⟨hy,hyx⟩) (mem_filter.mpr ⟨hz,hzx⟩)

lemma no_leaf_pair (hu : Joined G U) (hn : 2 < U.card) (hx : x ∈ U) (hy : y ∈ U)
    (hxy : G.Adj x y) (hl : inside G U x = 1) (hk : inside G U y = 1) : False := by
  have hc : U ⊆ {x,y} := by
    apply hu.closed (insert_subset hx (singleton_subset_iff.mpr hy)) (insert_nonempty _ _)
    intro v hv w hw hvw
    rcases mem_insert.mp hv with rfl|hv
    · exact mem_insert_of_mem (mem_singleton.mpr (one_at hl hw hy hvw hxy))
    · rw [mem_singleton.mp hv] at hvw
      exact mem_insert.mpr (.inl (one_at hk hw hx hvw hxy.symm))
  have := card_le_card hc
  rw [card_pair hxy.ne] at this
  omega

lemma code_pairs (h : LeafCode G U P) : ∃ k, P.card = 2*k := by
  obtain ⟨k,hk⟩ := arcs_twice G P
  have hs : arcs G P = P.card*1 := sum_const_nat (fun _ hx => h.2.1 _ (h.1 hx))
  exact ⟨k,by omega⟩

lemma leaf_pairs (hu : Joined G U) (hn : 2 < U.card) (h : LeafCode G U P) :
    2*leafCount G U ≤ P.card := by
  let L := U.filter (fun v => inside G U v = 1)
  have hl : L ⊆ P := fun _ hv => h.2.2.1 _ (mem_filter.mp hv).1 (mem_filter.mp hv).2
  have hs : (∑ v ∈ P, inside G L v) = L.card*1 := by
    rw [inside_incidence]
    exact sum_const_nat (fun _ hv => h.2.1 _ (h.1 (hl hv)))
  have hk : (∑ v ∈ P, (if v ∈ L then 1 else 0 : ℕ)) = L.card := by
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr hl]
    simp
  have hcost : ∑ v ∈ P, (inside G L v + if v ∈ L then 1 else 0) ≤ ∑ _v ∈ P, (1:ℕ) := by
    refine sum_le_sum ?_
    intro v hv
    split
    · next hvl =>
      have hz : inside G L v = 0 := by
        by_contra hne
        obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (L.filter (G.Adj v)).card from Nat.pos_of_ne_zero hne)
        obtain ⟨hw,ha⟩ := mem_filter.mp hw
        exact no_leaf_pair hu hn (h.1 hv) (h.1 (hl hw)) ha (mem_filter.mp hvl).2
          (mem_filter.mp hw).2
      omega
    · have := inside_mono (G:=G) hl v
      exact (Nat.add_zero _).le.trans (this.trans (h.2.1 _ (h.1 hv)).le)
  rw [sum_add_distrib,hs,hk,sum_const,smul_eq_mul] at hcost
  change 2*L.card ≤ P.card
  omega

lemma forest_mark_unique (hn : ∀ C : Ring G, ¬ C.verts ⊆ U)
    (hp : LeafCode G U P) (hq : LeafCode G U Q) : P = Q := by
  classical
  let D := U.filter (fun x => ¬ (x ∈ P ↔ x ∈ Q))
  have hd : D ⊆ U := filter_subset _ _
  by_contra hne
  have hne' : D.Nonempty := by
    by_contra hem
    apply hne
    ext x
    by_cases hu : x ∈ U
    · exact Classical.byContradiction (fun h => hem ⟨x,mem_filter.mpr ⟨hu,h⟩⟩)
    exact iff_of_false (fun h => hu (hp.1 h)) (fun h => hu (hq.1 h))
  have hall : ∀ v ∈ U, Sees G U v := by
    intro v hv
    obtain ⟨w,hw⟩ := card_pos.mp ((hp.2.1 _ hv).symm ▸ Nat.zero_lt_one :
      0 < (P.filter (G.Adj v)).card)
    exact ⟨w,hp.1 (mem_filter.mp hw).1,(mem_filter.mp hw).2⟩
  obtain ⟨v,hv,w,hw,hvw,huniq⟩ := choose_target hn hd hne' hall
  have hdup : ∀ a ∈ U, G.Adj v a → ∃ b ∈ D, b ≠ v ∧ G.Adj b a := by
    intro a ha hva
    have aux {R S : Finset V} (hr : LeafCode G U R) (hs : LeafCode G U S)
        (hrv : v ∈ R) (hsv : v ∉ S) :
        ∃ b ∈ U, (b ∈ S ∧ b ∉ R) ∧ b ≠ v ∧ G.Adj b a := by
      obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (S.filter (G.Adj a)).card by rw [hs.2.1 _ ha]; decide)
      obtain ⟨hb,hab⟩ := mem_filter.mp hb
      have hnv : b ≠ v := fun e => hsv (e ▸ hb)
      exact ⟨b,hs.1 hb,⟨hb,fun h => hnv (one_at (hr.2.1 _ ha) h hrv hab hva.symm)⟩,hnv,hab.symm⟩
    have hdiff := (mem_filter.mp hv).2
    by_cases h : v ∈ P
    · obtain ⟨b,hb,⟨hs,hr⟩,hne,hba⟩ := aux hp hq h (fun hz => hdiff (iff_of_true h hz))
      exact ⟨b,mem_filter.mpr ⟨hb,fun hh => hr (hh.mpr hs)⟩,hne,hba⟩
    · obtain ⟨b,hb,⟨hs,hr⟩,hne,hba⟩ := aux hq hp
        (Classical.byContradiction (fun hz => hdiff (iff_of_false h hz))) h
      exact ⟨b,mem_filter.mpr ⟨hb,fun hh => hr (hh.mp hs)⟩,hne,hba⟩
  have hl : (U.filter (G.Adj v)).card = 1 := by
    have he : U.filter (G.Adj v) = {w} := by
      ext a
      simp only [mem_filter,mem_singleton]
      exact ⟨fun ⟨ha,hva⟩ => huniq a ha hva (hdup a ha hva),by rintro rfl;exact ⟨hw,hvw⟩⟩
    rw [he,card_singleton]
  exact (mem_filter.mp hv).2 (iff_of_true (hp.2.2.1 _ (hd hv) hl) (hq.2.2.1 _ (hd hv) hl))

end Equality
