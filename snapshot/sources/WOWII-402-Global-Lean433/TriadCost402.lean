import TriadLayers402

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3500000
namespace Triad402
open Finset SimpleGraph Upper402 V
open Square402 (fibre)
variable {r k l : ℕ}
variable (f : Fin k → Fin r) (g : Fin l → Fin r) (j : Bool → Fin k) (v : Bool → Fin r)


theorem total (hr : 5 ≤ r) (hv : Function.Injective v) : (G f g j v).IsTotalNDominatingSet (r+1)
    (insert sky (U r k l)) := by
  have hh (u : Fin r) : hub u ∈ insert sky (U r k l) :=
    mem_insert_of_mem (mem_image_of_mem _ (mem_univ _))
  have nk := hv.ne (show true ≠ false by decide)
  have z : sky ∈ insert sky (U r k l) := mem_insert_self _ _
  constructor
  · intro x
    cases x with
    | sky =>
      have h : ({v true,v false} : Finset _).card ≤ 2 := (card_insert_le _ _).trans (by simp)
      obtain ⟨u,_,e⟩ := exists_mem_notMem_of_card_lt_card
        (show ({v true,v false} : Finset _).card < (univ : Finset (Fin r)).card by
          rw [card_univ,Fintype.card_fin];omega)
      simp only [mem_insert,mem_singleton,not_or] at e
      exact ⟨_,hh u,e⟩
    | peak _ | side _ _ | gift _ => exact ⟨_,z,True.intro⟩
    | core i => exact ⟨_,hh (f i),rfl⟩
    | leafPair i _ => exact ⟨_,hh (g i),rfl⟩
    | hub u =>
      by_cases a : u = v true
      · subst u; exact ⟨_,hh (v false),nk,.inl ⟨rfl,rfl⟩⟩
      by_cases b : u = v false
      · subst u; exact ⟨_,hh (v true),nk.symm,.inr ⟨rfl,rfl⟩⟩
      exact ⟨_,z,a,b⟩
  · rw [card_insert_of_notMem (by simp [U]),ucard]

theorem connected (hr : 5 ≤ r) (hv : Function.Injective v) : (G f g j v).Connected := by
  have reach : ∀ x, (G f g j v).Reachable (peak true) x := by
    intro x
    obtain ⟨y,hy,hxy⟩ := (total f g j v hr hv).isTotalDominating x
    rcases mem_insert.mp hy with rfl|hu
    · exact (show (G f g j v).Adj (peak true) sky from True.intro).reachable.trans hxy.symm.reachable
    obtain ⟨u,_,rfl⟩ := mem_image.mp hu
    exact (show (G f g j v).Adj (peak true) (hub u) from True.intro).reachable.trans hxy.symm.reachable
  exact (connected_iff (G f g j v)).mpr ⟨fun x y => (reach x).symm.trans (reach y),inferInstance⟩

def spare (D : Finset (V r k l)) : V r k l → Prop
  | sky | gift _ | peak _ => True
  | side i false => core i ∈ D ∨ side i true ∈ D
  | _ => False

instance (D : Finset (V r k l)) : DecidablePred (spare D) := by
  intro x
  cases x with
  | side i t => cases t <;> unfold spare <;> infer_instance
  | _ => unfold spare;infer_instance

def budget (D : Finset (V r k l)) := D.filter (spare D)
variable {D : Finset (V r k l)} (hd : (G f g j v).IsKDominating 2 D)

include hd in
theorem touch (x a b y : V r k l) (nx : (G f g j v).neighborFinset x = {a,b,y})
    (h : ¬ (a ∈ D ∧ b ∈ D)) (hx : x ∉ D) : y ∈ D := by
  by_contra ny
  have sub : D.filter ((G f g j v).Adj x) ⊆ {a,b} := by
    intro w hw
    obtain ⟨hw,hxw⟩ := mem_filter.mp hw
    rw [←mem_neighborFinset,nx] at hxw
    simp only [mem_insert,mem_singleton] at hxw ⊢
    rcases hxw with e|e|e
    · exact .inl e
    · exact .inr e
    · exact False.elim (ny (e ▸ hw))
  have eq := eq_of_subset_of_card_le sub ((show ({a,b}:Finset _).card ≤ 2 from
    (card_insert_le _ _).trans (by simp)).trans (hd _ hx))
  have hs := filter_subset ((G f g j v).Adj x) D
  rw [eq] at hs
  exact h ⟨hs (mem_insert_self _ _),hs (mem_insert_of_mem (mem_singleton_self _))⟩

theorem marked (hj : Function.Injective j) (t : Bool) :
    (G f g j v).neighborFinset (side (j t) true) = {sky,peak t,core (j t)} := by
  have ne : j true ≠ j false := hj.ne (by decide)
  ext x
  rw [mem_neighborFinset]
  cases x with
  | peak b => cases b <;> cases t <;> simp [G,rel,ne,ne.symm]
  | _ => simp [G,rel]

include hd in
theorem token (hj : Function.Injective j) (t : Bool) :
    ∃ x ∈ budget D, x=gift t ∨ x=side (j t) false ∨ (x=peak t ∧ sky ∈ D) := by
  by_cases h : sky ∈ D ∧ peak t ∈ D
  · exact ⟨_,mem_filter.mpr ⟨h.2,True.intro⟩, .inr (.inr ⟨rfl,h.1⟩)⟩
  by_cases a : gift t ∈ D
  · exact ⟨_,mem_filter.mpr ⟨a,True.intro⟩,.inl rfl⟩
  have y := touch f g j v hd _ _ _ _ (ng _ _ _ _ t) h a
  have c : core (j t) ∈ D ∨ side (j t) true ∈ D := by
    by_cases b : side (j t) true ∈ D
    · exact .inr b
    exact .inl (touch f g j v hd _ _ _ _ (marked _ _ _ _ hj t) h b)
  exact ⟨_,mem_filter.mpr ⟨y,c⟩,.inr (.inl rfl)⟩

include hd in
theorem extra (hk : 3 ≤ k) (hsky : sky ∉ D) (hp : ∀ t, peak t ∉ D) :
    ∃ i, side i false ∈ budget D ∧ i≠j true ∧ i≠j false := by
  have small : ({j true,j false} : Finset _).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card
    (show ({j true,j false} : Finset _).card < (univ : Finset (Fin k)).card by
      rw [card_univ,Fintype.card_fin]; omega)
  simp only [mem_insert,mem_singleton,not_or] at hi
  have both (t : Bool) : side i t ∈ D := by
    by_contra h
    have sub : D.filter ((G f g j v).Adj (side i t)) ⊆ {core i} := by
      intro x hx
      obtain ⟨hx,had⟩ := mem_filter.mp hx
      cases x with
      | sky => exact False.elim (hsky hx)
      | peak b => exact False.elim (hp b hx)
      | gift b => cases b <;> simp [G,rel,hi] at had
      | core a => exact mem_singleton.mpr (congrArg core (show a=i from had))
      | _ => simp [G,rel] at had
    have e := (hd _ h).trans (card_le_card sub)
    rw [card_singleton] at e
    omega
  exact ⟨i,mem_filter.mpr ⟨both false,.inr (both true)⟩,hi⟩

include hd in
theorem saved (hk : 3 ≤ k) (hj : Function.Injective j) : 3 ≤ (budget D).card := by
  obtain ⟨x,hx,ex⟩ := token f g j v hd hj true
  obtain ⟨y,hy,ey⟩ := token f g j v hd hj false
  have ne : j true ≠ j false := hj.ne (by decide)
  have hxy : x ≠ y := by
    rcases ex with rfl|rfl|⟨rfl,_⟩ <;> rcases ey with rfl|rfl|⟨rfl,_⟩ <;> simp [ne]
  have obtain_three (z : V r k l) (hz : z ∈ budget D) (xz : x ≠ z) (yz : y ≠ z) :
      3 ≤ (budget D).card := by
    have bound : 2 ≤ ((budget D).erase z).card := one_lt_card_iff.mpr
      ⟨x,y,mem_erase.mpr ⟨xz,hx⟩,mem_erase.mpr ⟨yz,hy⟩,hxy⟩
    rw [card_erase_of_mem hz] at bound
    omega
  by_cases hs : sky ∈ D
  · exact obtain_three sky (mem_filter.mpr ⟨hs,True.intro⟩)
      (by rcases ex with rfl|rfl|⟨rfl,_⟩ <;> simp) (by rcases ey with rfl|rfl|⟨rfl,_⟩ <;> simp)
  simp only [hs,and_false,or_false] at ex ey
  by_cases hp : ∃ t, peak t ∈ D
  · obtain ⟨t,ht⟩ := hp
    exact obtain_three (peak t) (mem_filter.mpr ⟨ht,True.intro⟩)
      (by rcases ex with rfl|rfl <;> simp) (by rcases ey with rfl|rfl <;> simp)
  push Not at hp
  obtain ⟨i,hi,hn,hn'⟩ := extra f g j v hd hk hs hp
  exact obtain_three _ hi (by rcases ex with rfl|rfl <;> simp [hn.symm])
    (by rcases ey with rfl|rfl <;> simp [hn'.symm])

#print axioms total
#print axioms connected
#print axioms saved
end Triad402
