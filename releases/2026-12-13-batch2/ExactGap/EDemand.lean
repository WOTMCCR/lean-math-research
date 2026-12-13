module
public import ECount

@[expose] public section
namespace Gap.Order.Three
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {J L : Finset V} {n : ℕ}

variable {P : Finset (Finset V)}

lemma tile_cost (ha : A.card = 4) (he : ∀ v ∈ A, k v = 3 ∧ inside G A v = 2)
    (hf : Fits G k U) : (U ∩ A).card ≤ 2 := by
  let T := U ∩ A
  have ht : T ⊆ A := inter_subset_right
  have h₁ := hf.mono (show T ⊆ U from inter_subset_left)
  have hl (v : V) (hv : v ∈ T) : 1 ≤ inside G (A \ T) v := by
    have := he v (ht hv)
    have := h₁ v hv
    have := inside_split G ht v
    omega
  have hu (v : V) (hv : v ∈ A \ T) : inside G T v ≤ 2 :=
    (inside_mono ht v).trans_eq (he _ (mem_sdiff.mp hv).1).2
  have hh : (∑ _ ∈ T, (1:ℕ)) ≤ edgesBetween G T (A \ T) := sum_le_sum hl
  have hb : edgesBetween G (A \ T) T ≤ ∑ _ ∈ A \ T, 2 := sum_le_sum hu
  rw [sum_const,smul_eq_mul,edges_comm] at hh
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset ht,ha] at hb
  change T.card ≤ 2
  omega

lemma Pattern.max_pack (hp : Pattern G k S P) (hu : U ⊆ S) (hf : Fits G k U) :
    U.card ≤ 2*P.card := by
  have hm (v : V) (hv : v ∈ U) : 1 ≤ mult P v := by
    by_cases h : ∃ A ∈ P, v ∈ A
    · obtain ⟨A,hA,ha⟩ := h
      rw [hp.mult_of_mem hA ha]
    push Not at h
    have := hp.rest _ (hu hv) h
    have := hf v hv
    omega
  have ht (A : Finset V) (hA : A ∈ P) : (U ∩ A).card ≤ 2 :=
    tile_cost (hp.tile _ hA).2.1 (hp.tile _ hA).2.2 hf
  have h₁ := sum_le_sum hm
  have h₂ := sum_le_sum ht
  rw [sum_const,smul_eq_mul,incidences] at h₁
  rw [sum_const,smul_eq_mul] at h₂
  omega

variable [Fintype V]

lemma pack_exists (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ U : Finset V, Fits G (fun v => G.degree v) U ∧
      U.card + G.kDominationNumber 2 = Fintype.card V := by
  have he : {g | ∃ D : Finset V, G.IsKDominating 2 D ∧ D.card = g}.Nonempty :=
    ⟨_,univ,by simp [IsKDominating],rfl⟩
  obtain ⟨D,hD,hcard⟩ := Nat.sInf_mem he
  change D.card = G.kDominationNumber 2 at hcard
  refine ⟨univ \ D,?_,?_⟩
  · intro v hv
    have hl : 2 ≤ inside G D v := hD _ (mem_sdiff.mp hv).2
    have hh := inside_split G (subset_univ D) v
    rw [inside_full (fun _ _ => mem_univ _)] at hh
    dsimp only
    omega
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  have := card_le_univ D
  omega

omit [DecidableEq V] in
lemma ann_generic (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    3*G.annihilationNumber ≤ G.edgeFinset.card + 2*(leaves G).card +
      (univ.filter (fun v => G.degree v = 2)).card := by
  have hcount (r : ℕ) : (degreeMultiset G).count r =
      (univ.filter (fun v => G.degree v = r)).card := by
    unfold degreeMultiset
    rw [Multiset.count_map,← Finset.filter_val,Finset.card_val]
    congr 1;ext v;simp [eq_comm]
  have hbag (s : Multiset ℕ) (h : ∀ d ∈ s, 1 ≤ d) :
      3*s.card ≤ s.sum + 2*s.count 1 + s.count 2 := by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons d s ih =>
      have hd := h d (by simp)
      have hi := ih (fun x hx => h x (by simp [hx]))
      rw [Multiset.card_cons,Multiset.sum_cons,Multiset.count_cons,Multiset.count_cons]
      split_ifs <;> omega
  unfold leaves
  have ha : G.annihilationNumber ≤ (G.edgeFinset.card +
      2*(univ.filter (fun v => G.degree v = 1)).card + (univ.filter (fun v => G.degree v = 2)).card)/3 := by
    apply Finset.sup_le
    intro s hs
    obtain ⟨hm,hb⟩ := mem_filter.mp hs
    have hsub := Finset.mem_Iic.mp hm
    have h₁ := Multiset.count_le_of_le 1 hsub
    have h₂ := Multiset.count_le_of_le 2 hsub
    rw [hcount] at h₁ h₂
    change s.sum ≤ G.edgeFinset.card at hb
    have hdeg (d : ℕ) (hd : d ∈ s) : 1 ≤ d := by
      obtain ⟨v,_,rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le hsub hd)
      exact positive hG hn _
    have := hbag s hdeg
    omega
  omega

lemma Pattern.gap (hp : Pattern G (fun v => G.degree v) univ P)
    (hG : G.Connected) {r : ℕ} (hn : Fintype.card V = 18*r+2) (hc : P.card = 3*r) :
    G.annihilationNumber + 1 + r ≤ G.kDominationNumber 2 := by
  have hs := hp.statistics hG (by omega)
  obtain ⟨U,hf,cu⟩ := pack_exists G
  have hm := hp.max_pack (subset_univ U) hf
  have ha := ann_generic hG (by omega)
  have he : univ.filter (fun v => G.degree v = 2) = ∅ := by
    apply filter_false_of_mem
    intro x _
    have := (hp.degree_info hG (by omega) x).2.2
    omega
  rw [he,card_empty] at ha
  omega

end Gap.Order.Three
