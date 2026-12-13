module
public import HSum
public import HWeights

@[expose] public section
namespace HG
open Finset SimpleGraph

open Node

variable {P : Input} {k : ℕ}


lemma order (P : Input) (k : ℕ) :
    Fintype.card (Node P k) = tips P k + (P.n+3*k) + P.m + 4*tiles P + 1 := by
  have h := total (P:=P) (k:=k) (fun _ => 1)
  simp [Point] at h
  unfold tips
  omega

set_option maxHeartbeats 600000 in
lemma edges (P : Input) (k : ℕ) :
    (graph P k).edgeFinset.card + 3 = tips P k + 3*(2*tiles P + k) := by
  have h := total (P:=P) (k:=k) (fun v => (graph P k).degree v)
  rw [sum_degrees_eq_twice_card_edges] at h
  simp only [degree,wt,sum_add_distrib] at h
  rw [incidence] at h
  have he : ∑ j, (P.line j).card = inc P := rfl
  rw [he] at h
  simp [Point] at h
  unfold tips
  unfold tiles at *
  omega

def light (P : Input) (k : ℕ) : Finset (Node P k) := univ.filter fun v => (graph P k).degree v = 1

def cubic (P : Input) (k : ℕ) : Finset (Node P k) := univ.filter fun v => (graph P k).degree v = 3

lemma ind_card {V : Type} [Fintype V] (d : V → ℕ) (c : ℕ) :
    ∑ v, (if d v = c then 1 else 0) = (univ.filter fun v => d v = c).card := by
  simp

lemma count_light (P : Input) (k : ℕ) : (light P k).card = tips P k := by
  have h := total (P:=P) (k:=k) (fun v => if fringe v then 1 else 0)
  let D := graph P k
  have eq (v : Node P k) : fringe v = true ↔ D.degree v = 1 := by
    change fringe v = true ↔ (graph P k).degree v = 1
    rcases weights v with h|h
    · simp [h.1,h.2]
    · simp [h.1,show (graph P k).degree v ≠ 1 by omega]
  have ha : ∑ v : Node P k, (if fringe v then 1 else 0) = (light P k).card := by
    simp_rw [eq]
    exact ind_card (fun v => D.degree v) 1
  rw [ha] at h
  simp [fringe,Point] at h
  unfold tips
  omega

set_option maxHeartbeats 600000 in
lemma count_cube (P : Input) (k : ℕ) : 2*tiles P+k-1 ≤ (cubic P k).card := by
  have h := total (P:=P) (k:=k) (fun v => if (graph P k).degree v = 3 then 1 else 0)
  have he : ∑ v, (if (graph P k).degree v = 3 then 1 else 0) = (cubic P k).card := by
    exact ind_card (fun v => (graph P k).degree v) 3
  rw [he] at h
  have hm :
      3*k ≤ ∑ u : Point P k, (if (graph P k).degree (x u) = 3 then 1 else 0) := by
    rw [ind_card (fun u : Point P k => (graph P k).degree (x u)) 3]
    let J : Finset (Point P k) := univ.image Sum.inr
    have hJ : J.card = 3*k := by simp [J,card_image_of_injective _ Sum.inr_injective]
    conv_lhs => rw [← hJ]
    apply card_le_card
    intro u hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨mem_univ _,by rw [degree,wt,dummy];simp⟩
  simp only [degree,wt] at h hm
  simp at h hm
  omega

end HG
