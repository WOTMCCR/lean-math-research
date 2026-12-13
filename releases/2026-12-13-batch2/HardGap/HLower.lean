module
public import HHit

@[expose] public section
namespace HG
open Finset SimpleGraph

open Node

variable {P : Input} {k : ℕ}
variable {D : Finset (Node P k)}

def unit (D : Finset (Node P k)) (v : Node P k) : ℕ := if v ∈ D then 1 else 0

def load (D : Finset (Node P k)) (i : Fin (tiles P)) : ℕ :=
  unit D (p i) + unit D (a i) + unit D (b i) + unit D (c i)

lemma apart (D : Finset (Node P k)) (h : (graph P k).IsKDominating 2 D) :
    D.card = tips P k + unit D hub + (marked D).card + (paid D).card + ∑ i, load D i := by
  have hv : (∑ v, unit D v) = D.card := by simp [unit]
  have hx : (∑ u, unit D (x u)) = (marked D).card := by simp [unit,marked,sum_boole]
  have hy : (∑ j, unit D (y j)) = (paid D).card := by simp [unit,paid,sum_boole]
  have one (v : Node P k) (hf : fringe v = true) : unit D v = 1 := ite_eq_left (lite h hf)
  have h₁ (u : Point P k) : unit D (x u) + unit D (l u) + unit D (r u) =
      unit D (x u) + 2 := by rw [one (l u) rfl,one (r u) rfl]
  have h₂ (i : Fin (tiles P)) :
      unit D (p i) + unit D (a i) + unit D (b i) + unit D (c i) +
      unit D (ta i) + unit D (tb i) + unit D (tc i) = load D i + 3 := by
    unfold load
    rw [one (ta i) rfl,one (tb i) rfl,one (tc i) rfl]
  have hz := total (unit D)
  rw [hv,one fst rfl,one snd rfl] at hz
  simp only [h₁,h₂,show ∀ j, unit D (leaf j) = 1 from fun _ => one _ rfl] at hz
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,hx,hy] at hz
  simp only [sum_const,card_univ,point_card,Fintype.card_fin,smul_eq_mul] at hz
  unfold tips
  omega

lemma triple (h : (graph P k).IsKDominating 2 D) {u v w z : Node P k}
    (he : nbr u = {v,w,z}) : u ∈ D ∨ v ∈ D ∨ w ∈ D := by
  by_contra! hn
  have hsub : D.filter ((graph P k).Adj u) ⊆ {z} := by
    intro y' hy
    obtain ⟨hy,ha⟩ := mem_filter.mp hy
    rw [adj,he,mem_insert,mem_insert,mem_singleton] at ha
    rcases ha with rfl|rfl|rfl
    · exact (hn.2.1 hy).elim
    · exact (hn.2.2 hy).elim
    · exact mem_singleton_self _
  have h₁ := card_le_card hsub
  rw [card_singleton] at h₁
  have := h _ hn.1
  omega

lemma tile_min (h : (graph P k).IsKDominating 2 D) (i : Fin (tiles P)) : 2 ≤ load D i := by
  have h₁ := triple (u:=a i) (v:=p i) (w:=b i) (z:=ta i) h rfl
  have h₂ := triple (u:=b i) (v:=a i) (w:=c i) (z:=tb i) h rfl
  have h₃ := triple (u:=c i) (v:=b i) (w:=p i) (z:=tc i) h rfl
  have h₄ := triple (u:=p i) (v:=a i) (w:=c i) (z:=hub) h
    (by ext w; simp [nbr]; tauto)
  unfold load unit
  split_ifs <;> first | omega | tauto

lemma lower (h : (graph P k).IsKDominating 2 D) :
    tips P k + 2*tiles P + tau P ≤ D.card := by
  have ht : 2*tiles P ≤ ∑ i, load D i := by
    have hh := sum_le_sum (s:=univ) (fun i _ => tile_min h i)
    simpa [Nat.mul_comm] using hh
  have := project h
  have := apart D h
  omega

end HG
