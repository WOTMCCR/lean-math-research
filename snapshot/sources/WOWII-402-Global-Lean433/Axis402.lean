import Stop402


/-! The borderline case: two adjacent hubs whose open neighbourhoods
partition the vertices, and one pendant vertex at the smaller hub. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2100000

namespace Global402
open Finset SimpleGraph Upper402 Stop402
variable {α : Type*} [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj]

omit [Fintype α] in
theorem double {D : Finset α} {x y z : α} (hy : y ∈ D) (hz : z ∈ D)
    (ay : G.Adj x y) (az : G.Adj x z) (hne : y ≠ z) :
    2 ≤ (D.filter (G.Adj x)).card :=
  one_lt_card_iff.mpr ⟨_,_,mem_filter.mpr ⟨hy,ay⟩,mem_filter.mpr ⟨hz,az⟩,hne⟩

theorem via {D : Finset α} (hn : D.card < G.maxDegree) (hd : G.IsKDominating 2 D) :
    G.kDominationNumber 2 < G.maxDegree :=
  (G.kDominationNumber_le_of_isKDominating hd).trans_lt hn

theorem other_high (G : SimpleGraph α) [DecidableRel G.Adj] (hX : (X G).card = 0) {x w : α}
    (hw : w ∈ maxLayer G) (hac : G.Adj x w) : ∃ u ∈ maxLayer G, u ≠ w ∧ G.Adj x u := by
  by_contra! h
  have hmem : x ∈ X G := by
    refine mem_filter.mpr ⟨mem_univ _,card_eq_one.mpr ⟨w,?_⟩⟩
    ext y
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hy,hxy⟩
      by_contra n
      exact h y hy n hxy
    · rintro rfl
      exact ⟨hw,hac⟩
  exact (not_lt_of_ge hX.le) (card_pos.mpr ⟨x,hmem⟩)

structure Axis (G : SimpleGraph α) [DecidableRel G.Adj] where
  u : α
  v : α
  l : α
  large : 7 ≤ G.maxDegree
  ord : Fintype.card α + 1 = 2 * G.maxDegree
  du : G.degree u = G.maxDegree
  dv : G.degree v + 1 = G.maxDegree
  cross : ∀ x, G.Adj x u ↔ ¬ G.Adj x v
  leaf : ∀ x, G.Adj l x ↔ x = v
  x0 : (X G).card = 0

namespace Axis
variable (C : Axis G)
def A := G.neighborFinset C.u
def B := G.neighborFinset C.v


theorem memA {x : α} : x ∈ C.A ↔ G.Adj x C.u := by
  rw [A,mem_neighborFinset,adj_comm]
theorem memB {x : α} : x ∈ C.B ↔ G.Adj x C.v := by
  rw [B,mem_neighborFinset,adj_comm]
theorem side (x : α) : x ∈ C.A ↔ x ∉ C.B := by rw [C.memA,C.memB,C.cross]
theorem other (x : α) : x ∈ C.B ↔ x ∉ C.A := by rw [C.side,not_not]
theorem part (x : α) : x ∈ C.A ∨ x ∈ C.B := by rw [C.side]; tauto
theorem sizeA : C.A.card = G.maxDegree := by rw [A,card_neighborFinset_eq_degree,C.du]
theorem sizeB : C.B.card + 1 = G.maxDegree := by rw [B,card_neighborFinset_eq_degree,C.dv]
theorem vu : G.Adj C.v C.u := (C.cross _).mpr (by simp)
theorem vA : C.v ∈ C.A := C.memA.mpr C.vu
theorem uB : C.u ∈ C.B := C.memB.mpr C.vu.symm
theorem lB : C.l ∈ C.B := C.memB.mpr ((C.leaf _).mpr rfl)
theorem uh : C.u ∈ maxLayer G := mem_filter.mpr ⟨mem_univ _,C.du⟩
theorem vn : C.v ∉ maxLayer G := by
  intro h
  have := (mem_filter.mp h).2
  have := C.dv
  omega
theorem dl : G.degree C.l = 1 := by
  have h : G.neighborFinset C.l = {C.v} := by ext x; rw [mem_neighborFinset,C.leaf,mem_singleton]
  rw [← card_neighborFinset_eq_degree,h,card_singleton]
theorem ln : C.l ∉ maxLayer G := by
  intro h
  have := (mem_filter.mp h).2
  have := C.dl
  have := C.large
  omega
theorem lu : C.l ≠ C.u := fun e => C.ln (e.symm ▸ C.uh)
theorem lv : C.l ≠ C.v := (C.memB.mp C.lB).ne

theorem alternative {x : α} (h : x ∈ C.A) :
    ∃ y ∈ maxLayer G, y ≠ C.u ∧ G.Adj x y :=
  other_high G C.x0 C.uh (C.memA.mp h)

variable [DecidableEq α]
def L := C.B.erase C.u
def rest (P : Finset α) := univ.filter fun x =>
  x ≠ C.u ∧ x ≠ C.v ∧ x ∉ P ∧ (P.filter (G.Adj x)).card = 0

def good (P : Finset α) (r : α) :=
  r ∈ P ∧ P.card ≤ (witness G C.L P r).card + 2

structure Frame (C : Axis G) where
  P : Finset α
  ph : P ⊆ maxLayer G
  pu : C.u ∉ P
  pn : P.Nonempty
  pm : multi G C.L P
  rule : ∀ z ∈ P, ∃ r, C.good P r ∧ (P.card ≤ 1 ∨ r ≠ z)

theorem frame : Nonempty C.Frame := by
  let H := (maxLayer G).erase C.u
  obtain ⟨y,hy,ny,_⟩ := C.alternative C.vA
  have mh : multi G C.L H := by
    intro x hx _ he
    have n : ¬ G.Adj x C.u := fun e =>
      (C.other _).mp (mem_erase.mp hx).2 (C.memA.mpr e)
    have eq : H.filter (G.Adj x) = (maxLayer G).filter (G.Adj x) := by
      ext a
      simp only [H,mem_filter,mem_erase]
      exact ⟨fun e => ⟨e.1.2,e.2⟩,fun e => ⟨⟨fun t => n (t ▸ e.2),e.1⟩,e.2⟩⟩
    rw [eq] at he
    have pos : 0 < (X G).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,he⟩⟩
    exact (ne_of_gt pos) C.x0
  obtain ⟨P,ph,pn,pm,rule⟩ := stop G C.L H ⟨y,mem_erase.mpr ⟨ny,hy⟩⟩ mh
  refine ⟨P,ph.trans (erase_subset _ _),fun h => notMem_erase _ _ (ph h),pn,pm,?_⟩
  intro z hz
  obtain ⟨r,hr,hne,sz⟩ := rule z hz
  exact ⟨r,⟨hr,sz⟩,hne⟩

namespace Frame
variable {C : Axis G} (F : C.Frame)
def R := C.rest F.P
def D := F.P ∪ F.R
theorem pd : F.P ⊆ F.D := subset_union_left
theorem rd : F.R ⊆ F.D := subset_union_right
theorem pv : C.v ∉ F.P := fun h => C.vn (F.ph h)
theorem pl : C.l ∉ F.P := fun h => C.ln (F.ph h)
theorem ur : C.u ∉ F.R := fun h => (mem_filter.mp h).2.1 rfl
theorem vr : C.v ∉ F.R := fun h => (mem_filter.mp h).2.2.1 rfl
theorem lr : C.l ∈ F.R := by
  refine mem_filter.mpr ⟨mem_univ _,C.lu,C.lv,F.pl,card_filter_eq_zero_iff.mpr ?_⟩
  intro x hx h
  exact F.pv ((C.leaf x).mp h ▸ hx)
theorem ud : C.u ∉ F.D := fun h => (mem_union.mp h).elim F.pu F.ur
theorem vd : C.v ∉ F.D := fun h => (mem_union.mp h).elim F.pv F.vr
theorem ld : C.l ∈ F.D := F.rd F.lr
theorem pr : Disjoint F.P F.R := disjoint_left.mpr fun _ h k => (mem_filter.mp k).2.2.2.1 h
theorem sizeD : F.D.card = F.P.card + F.R.card := card_union_of_disjoint F.pr
theorem silent {x y : α} (hx : x ∈ F.R) (hy : y ∈ F.P) : ¬ G.Adj x y :=
  card_filter_eq_zero_iff.mp (mem_filter.mp hx).2.2.2.2 _ hy

theorem touched {x : α} (out : x ∉ F.D) (hu : x ≠ C.u) (hv : x ≠ C.v) :
    0 < (F.P.filter (G.Adj x)).card := by
  by_contra! h
  exact out (F.rd (mem_filter.mpr
    ⟨mem_univ _,hu,hv,fun e => out (F.pd e),Nat.eq_zero_of_le_zero h⟩))

theorem twice {x : α} (out : x ∉ F.D) (hb : x ∈ C.B) (hu : x ≠ C.u) :
    2 ≤ (F.P.filter (G.Adj x)).card := by
  have := F.touched out hu (C.memB.mp hb).ne
  have := F.pm x (mem_erase.mpr ⟨hu,hb⟩) (fun e => out (F.pd e))
  omega

theorem loose (hc : F.D.card + 1 < G.maxDegree) :
    G.kDominationNumber 2 < G.maxDegree := by
  let S := insert C.u F.D
  apply via (G:=G) (D:=S) ((card_insert_le _ _).trans_lt hc)
  intro x out
  have xu : x ≠ C.u := fun e => out (mem_insert.mpr (.inl e))
  have xd : x ∉ F.D := fun e => out (mem_insert_of_mem e)
  have inc : F.D ⊆ S := subset_insert _ _
  rcases C.part x with ha|hb
  · by_cases xv : x = C.v
    · subst x
      exact double (mem_insert_self _ _) (inc F.ld) C.vu (C.memB.mp C.lB).symm C.lu.symm
    obtain ⟨y,hy⟩ := card_pos.mp (F.touched xd xu xv)
    obtain ⟨yp,ay⟩ := mem_filter.mp hy
    exact double (mem_insert_self _ _) (inc (F.pd yp)) (C.memA.mp ha) ay
      (fun e => F.pu (e ▸ yp))
  exact (F.twice xd hb xu).trans (card_le_card (filter_subset_filter _ (F.pd.trans inc)))

end Frame
end Axis
#print axioms Axis.frame
#print axioms Axis.Frame.loose
end Global402
