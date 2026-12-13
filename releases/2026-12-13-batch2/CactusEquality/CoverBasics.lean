module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section

namespace Mixed
open Finset

variable {V : Type*} [DecidableEq V]

def charge (e : Finset V) : ℕ := if e.card = 2 then 2 else 1

def price (F : Finset (Finset V)) : ℕ := ∑ e ∈ F, charge e

def incidence (F : Finset (Finset V)) (x : V) : Finset (Finset V) :=
  F.filter (fun e => x ∈ e)

def Hits (D : Finset V) (F : Finset (Finset V)) : Prop :=
  ∀ e ∈ F, ∃ x ∈ D, x ∈ e

def Valid (X : Finset V) (F : Finset (Finset V)) : Prop :=
  ∀ e ∈ F, e ⊆ X ∧ 2 ≤ e.card

def Solves (X : Finset V) (F : Finset (Finset V)) : Prop :=
  ∃ D : Finset V, Hits D F ∧ 6*D.card ≤ 2*X.card + price F

def InductiveBound (X : Finset V) : Prop :=
  ∀ Y : Finset V, Y ⊂ X → ∀ F : Finset (Finset V), Valid Y F → Solves Y F

omit [DecidableEq V] in
lemma card_le_price (F : Finset (Finset V)) : F.card ≤ price F := by
  have h : (∑ _e ∈ F, (1 : ℕ)) ≤ ∑ e ∈ F, charge e :=
    sum_le_sum (fun e _ => by unfold charge; split <;> omega)
  simpa [price] using h

omit [DecidableEq V] in
lemma price_mono {F G : Finset (Finset V)} (h : F ⊆ G) : price F ≤ price G :=
  sum_le_sum_of_subset h

lemma price_insert {F : Finset (Finset V)} {e : Finset V} (h : e ∉ F) :
    price (insert e F) = charge e + price F := sum_insert h

lemma price_insert_le (F : Finset (Finset V)) (e : Finset V) :
    price (insert e F) ≤ charge e + price F := by
  by_cases h : e ∈ F
  · rw [insert_eq_of_mem h]; omega
  · exact le_of_eq (price_insert h)

lemma price_image_le {ι : Type*} (I : Finset ι) (f : ι → Finset V) :
    price (I.image f) ≤ ∑ i ∈ I, charge (f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [price]
  | @insert x s hx ih =>
    rw [image_insert, sum_insert hx]
    exact (price_insert_le _ _).trans (Nat.add_le_add_left ih _)

lemma erase_lt {X : Finset V} {x : V} (hx : x ∈ X) :
    X.erase x ⊂ X :=
  (ssubset_iff_of_subset (erase_subset _ _)).mpr ⟨x,hx,notMem_erase _ _⟩

lemma erase_card {X : Finset V} {x : V} (hx : x ∈ X) :
    (X.erase x).card + 1 = X.card := by
  have h : 0 < X.card := card_pos.mpr ⟨_,hx⟩
  rw [card_erase_of_mem hx]
  omega

lemma price_remove (F : Finset (Finset V)) (x : V) :
    price (incidence F x) + price (F.filter (fun e => x ∉ e)) = price F := by
  unfold price incidence
  exact sum_filter_add_sum_filter_not _ _ _

lemma pick_variable {X : Finset V} {F : Finset (Finset V)}
    (hf : Valid X F) (ih : InductiveBound X)
    (x : V) (hx : x ∈ X)
    (sufficient : 4 ≤ price (incidence F x) ∨
      (3 ≤ price (incidence F x) ∧ price F = X.card)) :
    Solves X F := by
  have h : Valid (X.erase x) (F.filter fun e => x ∉ e) := by
    intro e he
    obtain ⟨he,hn⟩ := mem_filter.mp he
    refine ⟨?_,(hf e he).2⟩
    intro z hz
    exact mem_erase.mpr ⟨by rintro rfl; exact hn hz, (hf e he).1 hz⟩
  obtain ⟨D,hd,hc⟩ := ih _ (erase_lt hx) _ h
  refine ⟨insert x D,?_,?_⟩
  · intro e he
    by_cases hxe : x ∈ e
    · exact ⟨x,mem_insert_self _ _,hxe⟩
    obtain ⟨z,hz,hze⟩ := hd _ (mem_filter.mpr ⟨he,hxe⟩)
    exact ⟨z,mem_insert_of_mem hz,hze⟩
  · have := card_insert_le x D
    have hm := erase_card hx
    have hu := price_remove F x
    omega

lemma forbid_variable {X : Finset V} {F : Finset (Finset V)}
    (hf : Valid X F) (ih : InductiveBound X)
    (hlarge : ∀ e ∈ F, 3 ≤ e.card)
    (x : V) (hx : x ∈ X)
    (hsmall : ((incidence F x).filter (fun e => e.card = 3)).card ≤ 2) :
    Solves X F := by
  let f := fun e : Finset V => e.erase x
  have hv : Valid (X.erase x) (F.image f) := by
    intro e he
    obtain ⟨a,ha,rfl⟩ := mem_image.mp he
    refine ⟨fun z hz => ?_,?_⟩
    · obtain ⟨h₁,h₂⟩ := mem_erase.mp hz
      exact mem_erase.mpr ⟨h₁,(hf a ha).1 h₂⟩
    · have hc := hlarge a ha
      dsimp [f]
      by_cases hx' : x ∈ a
      · rw [card_erase_of_mem hx']; omega
      · rw [erase_eq_of_notMem hx']; omega
  have hw : price (F.image f) ≤ price F + 2 := by
    let p := fun e : Finset V => x ∈ e ∧ e.card = 3
    have hfilter : F.filter p = (incidence F x).filter (fun e => e.card = 3) := by
      ext e; simp [incidence,p,and_assoc]
    have hstep : (∑ e ∈ F, charge (f e)) ≤
        ∑ e ∈ F, (charge e + if p e then 1 else 0) := by
      apply sum_le_sum
      intro e he
      have hc := hlarge e he
      simp only [charge,f,p]
      by_cases hxe : x ∈ e
      · rw [card_erase_of_mem hxe]; simp only [hxe,true_and]; split_ifs <;> omega
      · simp [hxe]
    rw [sum_add_distrib, sum_boole, hfilter] at hstep
    simp only [Nat.cast_id] at hstep
    exact (price_image_le F f).trans (hstep.trans (Nat.add_le_add_left hsmall _))
  obtain ⟨D,hd,hc⟩ := ih _ (erase_lt hx) _ hv
  refine ⟨D,?_,?_⟩
  · intro e he
    obtain ⟨z,hz,hze⟩ := hd (f e) (mem_image_of_mem _ he)
    exact ⟨z,hz,(mem_erase.mp hze).2⟩
  · have := erase_card hx
    omega

end Mixed
