module
public import ForestDual

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj]
  {U P D : Finset V} {x : V}

/-- A local certificate: each vertex sees exactly one marked vertex, every
leaf is marked, and no vertex of degree greater than two is marked. -/
def LeafCode (G : SimpleGraph V) [DecidableRel G.Adj] (U P : Finset V) : Prop :=
  P ⊆ U ∧
  (∀ x ∈ U, (P.filter (G.Adj x)).card = 1) ∧
  (∀ x ∈ U, (U.filter (G.Adj x)).card = 1 → x ∈ P) ∧
  (∀ x ∈ P, (U.filter (G.Adj x)).card ≤ 2)

lemma inside_incidence (G : SimpleGraph V) [DecidableRel G.Adj] (P U : Finset V) :
    ∑ x ∈ P, inside G U x = ∑ y ∈ U, inside G P y := by
  simp_rw [inside_sum]
  rw [sum_comm]
  exact sum_congr rfl (fun y _ => sum_congr rfl
    (fun x _ => by simp only [G.adj_comm x y]))

lemma inside_pos (h : Sees G U x) : 0 < inside G U x := by
  obtain ⟨y,hy,ha⟩ := h
  exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,ha⟩⟩

lemma code_size (h : LeafCode G U P) : 2*P.card = U.card + leafCount G U := by
  obtain ⟨hs,hone,hl,hd⟩ := h
  have he : P.filter (fun v => inside G U v = 1) =
      U.filter (fun v => inside G U v = 1) := by
    ext v
    simp only [mem_filter]
    exact ⟨fun ⟨hv,he⟩ => ⟨hs hv,he⟩,fun ⟨hv,he⟩ => ⟨hl _ hv he,he⟩⟩
  have ht : track G U P = leafCount G U := by rw [track,he];rfl
  have hsum : ∑ v ∈ P, (inside G U v + (if inside G U v = 1 then 1 else 0)) =
      P.card * 2 := by
    refine sum_const_nat ?_
    intro v hv
    have h1 : inside G P v = 1 := hone _ (hs hv)
    have h2 : inside G U v ≤ 2 := hd _ hv
    have := inside_mono (G:=G) hs v
    split <;> omega
  rw [sum_add_distrib,inside_incidence,← track_sum,ht] at hsum
  have hcount : (∑ x ∈ U, inside G P x) = U.card*1 := sum_const_nat hone
  omega

lemma code_lower (h : LeafCode G U P) (hD : AllSeen G U D) : P.card ≤ D.card := by
  have hs : ∑ _x ∈ P, (1:ℕ) ≤ ∑ x ∈ P, inside G D x :=
    sum_le_sum (fun x hx => inside_pos (hD.2 x (h.1 hx)))
  rw [inside_incidence] at hs
  have he : (∑ y ∈ D, inside G P y) = D.card*1 :=
    sum_const_nat (fun y hy => h.2.1 _ (hD.1 hy))
  simpa using hs.trans_eq he

lemma pack_saturation (hp : P ⊆ U) (hadj : ∀ v ∈ U, Sees G U v)
    (hpack : ∀ v ∈ U, inside G P v ≤ 1)
    (hbig : U.card + leafCount G U ≤ 2*P.card) : LeafCode G U P := by
  have h₁ : ∀ v ∈ P, 2 ≤ inside G U v + (if inside G U v = 1 then 1 else 0) := by
    intro v hv
    have := inside_pos (hadj v (hp hv))
    split <;> omega
  have h₂ := sum_le_sum h₁
  have h₃ := sum_le_sum hpack
  have hk : P.filter (fun v => inside G U v = 1) ⊆ U.filter (fun v => inside G U v = 1) :=
    filter_subset_filter _ hp
  have h₄ : track G U P ≤ leafCount G U := card_le_card hk
  have hs : 2*P.card ≤ (∑ x ∈ U, inside G P x) + track G U P := by
    rw [sum_add_distrib,inside_incidence,← track_sum] at h₂
    simpa [mul_comm] using h₂
  have hcount : (∑ x ∈ U, inside G P x) ≤ U.card := by simpa using h₃
  have he₁ : (∑ x ∈ U, inside G P x) = U.card := by omega
  have he₂ : track G U P = leafCount G U := by omega
  have he₃ : 2*P.card = U.card + leafCount G U := by omega
  refine ⟨hp,?_,?_,?_⟩
  · exact (sum_eq_sum_iff_of_le hpack).mp (by simpa using he₁)
  · have he := eq_of_subset_of_card_le hk (show leafCount G U ≤ track G U P by omega)
    intro x hx h
    have hm : x ∈ P.filter (fun v => inside G U v = 1) := by
      rw [he]
      exact mem_filter.mpr ⟨hx,h⟩
    exact (mem_filter.mp hm).1
  · have hsat := (sum_eq_sum_iff_of_le h₁).mp (by
      rw [sum_add_distrib,inside_incidence,he₁,← track_sum,he₂]
      simpa [mul_comm] using he₃)
    intro x hx
    have := hsat x hx
    change inside G U x ≤ 2
    omega

variable [DecidableEq V]

lemma tree_code_equivalence (hu : Joined G U) (hn : ∀ C : Ring G, ¬C.verts ⊆ U)
    (hs : 1 < U.card) : TightTree G U ↔ ∃ P, LeafCode G U P := by
  constructor
  · intro h
    have hadj : ∀ v ∈ U, Sees G U v := fun _ hv => joined_adj hu hs hv
    obtain ⟨D,P,hD,hP,hdom,hpack,hsize⟩ := forest_dual hn (Subset.refl U) hadj
    have hb := h.2.2 D ⟨hD,hdom⟩
    exact ⟨P,pack_saturation hP hadj hpack (by omega)⟩
  · rintro ⟨P,hP⟩
    refine ⟨hu,hn,?_⟩
    intro D hD
    have := code_size hP
    have := code_lower hP hD
    omega

end Equality
