module
public import GraphTools
public import MixedCover

@[expose] public section

namespace Total
open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

def Miss (G : SimpleGraph V) (S : Finset V) (v : V) : Prop :=
  ∀ w ∈ S, ¬ G.Adj v w

structure Supports (G : SimpleGraph V) [DecidableRel G.Adj] (S L R : Finset V) : Prop where
  supp : ∀ v, v ∈ S ↔ ∃ w, G.Adj v w ∧ G.degree w = 1
  big : ∀ v ∈ S, 2 ≤ G.degree v
  leaf : ∀ v ∈ L, G.degree v = 1
  owns : ∀ v ∈ S, ∃ w ∈ L, G.Adj v w ∧ ∀ z ∈ L, G.Adj v z → z = w
  eqcard : L.card = S.card
  rest : ∀ v, v ∈ R ↔ v ∉ S ∧ v ∉ L

omit [DecidableEq V] [Fintype V] in
lemma select_on (S : Finset V) (p : V → V → Prop) (h : ∀ v ∈ S, ∃ w, p v w) :
    ∃ f : V → V, ∀ v ∈ S, p v (f v) := by
  classical
  refine ⟨fun v => if hv : v ∈ S then Classical.choose (h v hv) else v, ?_⟩
  intro v hv
  simp only [dite_eq_left hv]
  exact Classical.choose_spec (h v hv)

omit [DecidableEq V] in
lemma supports_exist (hG : G.Connected) (hn : 2 < Fintype.card V) :
    ∃ S L R, Supports G S L R := by
  classical
  let S := univ.filter (fun v => ∃ w, G.Adj v w ∧ G.degree w = 1)
  have hs (v : V) : v ∈ S ↔ ∃ w, G.Adj v w ∧ G.degree w = 1 := by simp [S]
  obtain ⟨f,hf⟩ := select_on S (fun v w => G.Adj v w ∧ G.degree w = 1) (fun v => (hs v).mp)
  let L := S.image f
  refine ⟨S,L,univ \ (S ∪ L),hs,?_,?_,?_,?_,?_⟩
  · intro v hv
    exact no_double_leaf hG hn (hf v hv).1.symm (hf v hv).2
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact (hf v hv).2
  · intro v hv
    refine ⟨f v, mem_image_of_mem _ hv,(hf v hv).1,?_⟩
    intro z hz hadj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    exact congrArg f (leaf_unique (hf u hu).2 (hf u hu).1.symm hadj.symm)
  · apply card_image_of_injOn
    intro u hu v hv huv
    have ha := (hf u hu).1
    rw [huv] at ha
    exact leaf_unique (hf v hv).2 ha.symm (hf v hv).1.symm
  · intro v; simp

variable {S L R : Finset V}

omit [DecidableEq V] in
lemma miss_leaf_free (hG : G.Connected) (hn : 2 < Fintype.card V)
    (p : Supports G S L R) {v : V} (hm : Miss G S v) : 2 ≤ G.degree v := by
  have h₁ := positive hG (by omega) v
  obtain ⟨w,hw⟩ := (G.degree_pos_iff_exists_adj _).mp h₁
  by_contra! he
  exact hm w ((p.supp w).mpr ⟨v,hw.symm,by omega⟩) hw

lemma miss_support_neighbors (p : Supports G S L R) {v : V} (hv : v ∈ S)
    (hm : Miss G S v) : (G.neighborFinset v ∩ R).card + 1 = G.degree v := by
  obtain ⟨w,hw,ha,hunique⟩ := p.owns v hv
  have hne : w ∉ G.neighborFinset v ∩ R :=
    fun h => ((p.rest w).mp (mem_inter.mp h).2).2 hw
  have he : insert w (G.neighborFinset v ∩ R) = G.neighborFinset v := by
    ext z
    simp only [mem_insert,mem_inter,mem_neighborFinset]
    constructor
    · rintro (rfl|⟨h,_⟩)
      · exact ha
      · exact h
    · intro h
      by_cases hz : z ∈ L
      · exact Or.inl (hunique z hz h)
      · exact Or.inr ⟨h,(p.rest z).mpr ⟨fun hz => hm z hz h,hz⟩⟩
  rw [← card_insert_of_notMem hne,he,G.card_neighborFinset_eq_degree]

lemma miss_ordinary_neighbors (p : Supports G S L R) {v : V} (hv : v ∉ S)
    (hm : Miss G S v) : (G.neighborFinset v ∩ R).card = G.degree v := by
  have hs : G.neighborFinset v ⊆ R := by
    intro z hz
    have ha := (G.mem_neighborFinset v z).mp hz
    exact (p.rest z).mpr ⟨fun h => hm z h ha,fun h => hv ((p.supp v).mpr ⟨z,ha,p.leaf z h⟩)⟩
  rw [inter_eq_left.mpr hs,G.card_neighborFinset_eq_degree]

lemma forced_exist (p : Supports G S L R) :
    ∃ T Y : Finset V,
      (∀ v, v ∈ T ↔ v ∈ S ∧ G.degree v = 2 ∧ Miss G S v) ∧
      Y ⊆ R ∧ Y.card ≤ T.card ∧
      (∀ v ∈ T, ∃ w ∈ Y, G.Adj v w) ∧ (∀ w ∈ Y, ∃ v ∈ S, G.Adj w v) := by
  classical
  let T := S.filter (fun v => G.degree v = 2 ∧ Miss G S v)
  have ht (v : V) : v ∈ T ↔ v ∈ S ∧ G.degree v = 2 ∧ Miss G S v := mem_filter
  have aux (v : V) (hv : v ∈ T) : ∃ w ∈ R, G.Adj v w := by
    obtain ⟨hs,hd,hm⟩ := (ht v).mp hv
    have hc := miss_support_neighbors p hs hm
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (G.neighborFinset v ∩ R).card by omega)
    exact ⟨w,(mem_inter.mp hw).2,(G.mem_neighborFinset v w).mp (mem_inter.mp hw).1⟩
  obtain ⟨f,hf⟩ := select_on T (fun v w => w ∈ R ∧ G.Adj v w) aux
  refine ⟨T,T.image f,ht,?_,card_image_le,?_,?_⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact (hf v hv).1
  · intro v hv
    exact ⟨f v,mem_image_of_mem _ hv,(hf v hv).2⟩
  · intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact ⟨v,((ht v).mp hv).1,(hf v hv).2.symm⟩

end Total
