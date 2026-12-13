module
public import WDomain

@[expose] public section
namespace WG
open Finset SimpleGraph


variable {V W : Type}

lemma measure (f : V → ℕ) (s : Finset V) (d : ℕ) :
    (s.val.map f).count d = ∑ v ∈ s, if f v = d then 1 else 0 := by
  rw [Multiset.count_map,← Finset.filter_val,Finset.card_val]
  simp only [sum_boole]
  congr 1; ext v; simp [eq_comm]

lemma compare_sets (f : V → ℕ) (g : W → ℕ) (s : Finset V) (t : Finset W)
    (h : ∀ a : ℕ → ℕ, ∑ v ∈ s, a (f v) = ∑ w ∈ t, a (g w)) :
    s.val.map f = t.val.map g := by
  apply Multiset.ext.mpr
  intro d
  rw [measure,measure]
  exact h (fun c => if c = d then 1 else 0)

variable [Fintype V] [Fintype W] (J : SimpleGraph V) (K : SimpleGraph W) [DecidableRel J.Adj] [DecidableRel K.Adj]

lemma blind_of_equitable (f : V → ℕ) (g : W → ℕ)
    (hg : univ.val.map f = univ.val.map g)
    (hl : ∀ x y, f x = g y →
      (J.neighborFinset x).val.map f = (K.neighborFinset y).val.map g) :
    blind J K := by
  classical
  intro X z step i
  suffices ∀ j : ℕ, ∃ a : ℕ → X, states J z step j = a ∘ f ∧ states K z step j = a ∘ g by
    obtain ⟨a,ha,hb⟩ := this i
    rw [ha,hb,← Multiset.map_map,← Multiset.map_map,hg]
  have rep (x : V) : ∃ y, f x = g y := by
    have hv : f x ∈ univ.val.map f := Multiset.mem_map.mpr ⟨x,mem_univ x,rfl⟩
    rw [hg] at hv
    obtain ⟨w,_,hw⟩ := Multiset.mem_map.mp hv
    exact ⟨w,hw.symm⟩
  have rep' (y : W) : ∃ x, f x = g y := by
    have hw : g y ∈ univ.val.map g := Multiset.mem_map.mpr ⟨y,mem_univ y,rfl⟩
    rw [← hg] at hw
    obtain ⟨v,_,hv⟩ := Multiset.mem_map.mp hw
    exact ⟨v,hv⟩
  intro j
  induction j with
  | zero => exact ⟨fun _ => z,rfl,rfl⟩
  | succ j ih =>
    obtain ⟨a,ha,hb⟩ := ih
    have he (x : V) (y : W) (h : f x = g y) :
        states J z step (j+1) x = states K z step (j+1) y := by
      simp only [states,ha,hb]
      rw [← Multiset.map_map,← Multiset.map_map,hl x y h]
      simp only [Function.comp_apply,h]
    have choice (c : ℕ) : ∃ b : X, (∀ x, f x = c → states J z step (j+1) x = b) ∧
        (∀ y, g y = c → states K z step (j+1) y = b) := by
      by_cases h : ∃ x, f x = c
      · obtain ⟨x,rfl⟩ := h
        obtain ⟨y,hy⟩ := rep x
        refine ⟨states J z step (j+1) x,?_,?_⟩
        · exact fun u hu => (he u y (hu.trans hy)).trans (he x y hy).symm
        · exact fun w hw => (he x w hw.symm).symm
      · refine ⟨z,fun x hx => (h ⟨x,hx⟩).elim,?_⟩
        intro y hy
        obtain ⟨x,hx⟩ := rep' y
        exact (h ⟨x,hx.trans hy⟩).elim
    choose b hb using choice
    exact ⟨b,funext (fun x => (hb _).1 x rfl),funext (fun y => (hb _).2 y rfl)⟩

end WG
