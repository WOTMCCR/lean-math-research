import Count402

/-! When the large hub has at most one neighbour in the proposed set,
exchange a vertex of B for a vertex of A. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2100000

namespace Global402
open Finset SimpleGraph Upper402 Stop402
variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

omit [Fintype α] [DecidableEq α] in
theorem unique {D : Finset α} {x y z : α} (h : (D.filter (G.Adj x)).card ≤ 1)
    (hy : y ∈ D) (hz : z ∈ D) (ay : G.Adj x y) (az : G.Adj x z) : y = z := by
  by_contra n
  have := double hy hz ay az n
  omega

namespace Axis
variable (C : Axis G)
theorem gap (bad : G.maxDegree ≤ G.kDominationNumber 2) :
    ∃ a ∈ C.A, a ≠ C.v ∧ ∀ y ∈ C.B, G.Adj a y → y = C.u := by
  by_contra! h
  have b := C.sizeB
  refine (not_lt_of_ge bad) (via (D:=C.B) (by omega) ?_)
  intro x hn
  have ha := (C.side _).mpr hn
  by_cases nv : x = C.v
  · subst x
    exact double C.uB C.lB C.vu (C.memB.mp C.lB).symm C.lu.symm
  obtain ⟨y,hy,hxy,ny⟩ := h x ha nv
  exact double hy C.uB hxy (C.memA.mp ha) ny

theorem missing {r a : α} (hr : r ∈ maxLayer G) (ha : a ∈ C.A) (h : ¬ G.Adj a r) :
    ∃ b ∈ C.B, G.Adj r b := by
  by_contra! n
  have sub : G.neighborFinset r ⊆ C.A.erase a := by
    intro x hx
    have ax := (G.mem_neighborFinset _ _).mp hx
    exact mem_erase.mpr ⟨fun e => h (e ▸ ax.symm),(C.side _).mpr (fun k => n x k ax)⟩
  have le := card_le_card sub
  rw [card_neighborFinset_eq_degree,(mem_filter.mp hr).2,card_erase_of_mem ha,C.sizeA] at le
  have := C.large
  omega

namespace Frame.Tight
variable {C : Axis G} {F : C.Frame} (T : F.Tight)

include T in
theorem fix_u (bad : G.maxDegree ≤ G.kDominationNumber 2)
    (weak : (F.D.filter (G.Adj C.u)).card ≤ 1) : False := by
  obtain ⟨a,ha,av,alone⟩ := C.gap bad
  obtain ⟨r,hr,rb,good⟩ :
      ∃ r ∈ F.P, r ∈ C.B ∧ (r = T.r ∨ r = T.s) := by
    by_cases rb : T.r ∈ C.B
    · exact ⟨_,T.rp,rb,.inl rfl⟩
    have sb : T.s ∈ C.B := by
      by_contra n
      exact T.rs (unique weak (F.pd T.rp) (F.pd T.sp)
        (C.memA.mp ((C.side _).mpr rb)).symm (C.memA.mp ((C.side _).mpr n)).symm)
    exact ⟨_,T.sp,sb,.inr rfl⟩
  have aR : a ∈ F.R := by
    by_contra e
    have ar : a ≠ r := fun t => (C.side _).mp ha (t ▸ rb)
    have ru := alone r rb (T.either ha av e good ar)
    exact F.pu (ru ▸ hr)
  have aD := F.rd aR
  have only {x : α} (xd : x ∈ F.D) (xa : x ∈ C.A) : x = a :=
    unique weak xd aD (C.memA.mp xa).symm (C.memA.mp ha).symm
  have inB {x : α} (xp : x ∈ F.P) : x ∈ C.B :=
    (C.other _).mpr fun h => Finset.disjoint_left.mp F.pr xp (only (F.pd xp) h ▸ aR)
  have rB := inB T.rp
  have sB := inB T.sp
  obtain ⟨t,th,tu,at'⟩ := C.alternative ha
  have tA := (C.side _).mpr (fun h => tu (alone _ h at'))
  have tv : t ≠ C.v := fun e => C.vn (e ▸ th)
  have tr : t ∉ F.R := fun h => at'.ne (only (F.rd h) tA).symm
  have atr := (T.hits _ tA tv tr).1 (fun e => (C.side _).mp tA (e ▸ rB))
  obtain ⟨b,hb,arb⟩ := C.missing (F.ph T.rp) ha (F.silent aR T.rp)
  let D := insert t (C.B.erase T.r)
  have sz : D.card < G.maxDegree := by
    have h := card_insert_le t (C.B.erase T.r)
    rw [card_erase_of_mem rB] at h
    have := C.sizeB
    have := C.large
    unfold D
    omega
  have keep {y : α} (yb : y ∈ C.B) (ne : y ≠ T.r) : y ∈ D :=
    mem_insert_of_mem (mem_erase.mpr ⟨ne,yb⟩)
  have uk := keep C.uB (fun e => F.pu (e ▸ T.rp))
  have tk : t ∈ D := mem_insert_self _ _
  refine (not_lt_of_ge bad) (via sz ?_)
  intro x hx
  by_cases eq : x = T.r
  · subst x
    exact double tk (keep hb arb.ne.symm) atr.symm arb (fun e => (C.side _).mp tA (e ▸ hb))
  have xa := (C.side _).mpr (fun h => hx (keep h eq))
  by_cases xv : x = C.v
  · subst x
    exact double uk (keep C.lB (fun e => F.pl (e ▸ T.rp))) C.vu (C.memB.mp C.lB).symm C.lu.symm
  by_cases xa' : x = a
  · subst x
    exact double uk tk (C.memA.mp ha) at' tu.symm
  have sn : x ≠ T.s := fun e => (C.side _).mp xa (e ▸ sB)
  have xs := (T.hits x xa xv (fun h => xa' (only (F.rd h) xa))).2 sn
  exact double uk (keep sB T.rs.symm) (C.memA.mp xa) xs (fun e => F.pu (e ▸ T.sp))

end Frame.Tight
end Axis
#print axioms Axis.gap
#print axioms Axis.Frame.Tight.fix_u
end Global402
