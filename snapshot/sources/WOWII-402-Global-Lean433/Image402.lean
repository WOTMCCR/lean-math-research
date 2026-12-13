import Small402

/-! Two exchanges in the last case: the detached set U is independent
and no outside vertex except u can meet it twice, unless we are done. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2100000

namespace Global402
open Finset SimpleGraph Upper402 Stop402
variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
namespace Axis.Frame.Tight.Corner
variable {C : Axis G} {F : C.Frame} {T : F.Tight} (Q : T.Corner)
include Q

theorem exchange {Z : Finset α} (size : Z.card < T.U.card)
    (cover : ∀ x ∈ T.U, x ∉ Z → ∃ y ∈ Z, y ≠ C.u ∧ G.Adj x y) :
    G.kDominationNumber 2 < G.maxDegree := by
  let S := insert C.u (insert C.v (insert T.r (insert C.l Z)))
  have sz : S.card < G.maxDegree := by
    have a := card_insert_le C.l Z
    have b := card_insert_le T.r (insert C.l Z)
    have c := card_insert_le C.v (insert T.r (insert C.l Z))
    have e := card_insert_le C.u (insert C.v (insert T.r (insert C.l Z)))
    have := T.cardU
    unfold S
    omega
  have uk : C.u ∈ S := mem_insert_self _ _
  have vk : C.v ∈ S := mem_insert_of_mem (mem_insert_self _ _)
  have rk : T.r ∈ S := mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have lk : C.l ∈ S := mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
  have inc : Z ⊆ S := by
    intro y h
    exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem h)))
  apply via sz
  intro x out
  have xu : x ≠ C.u := fun e => out (e ▸ uk)
  have xv : x ≠ C.v := fun e => out (e ▸ vk)
  have xr : x ≠ T.r := fun e => out (e ▸ rk)
  have xl : x ≠ C.l := fun e => out (e ▸ lk)
  by_cases xd : x ∈ F.D
  · by_cases xs : x = T.s
    · subst x
      exact double uk rk (C.memA.mp (F.onA Q.weak T.sp)) Q.rs_edge.symm (fun e => F.pu (e ▸ T.rp))
    have h := T.memU.mpr ⟨xs,xr,xl,xd⟩
    obtain ⟨y,hy,yu,xy⟩ := cover _ h (fun e => out (inc e))
    exact double uk (inc hy) (C.memA.mp (Q.ua h)) xy yu.symm
  have e := (Q.linked (F.memW.mpr ⟨xv,xu,xd⟩)).1
  rcases C.part x with ha|hb
  · exact double uk rk (C.memA.mp ha) e (fun h => F.pu (h ▸ T.rp))
  exact double vk rk (C.memB.mp hb) e (fun h => F.pv (h ▸ T.rp))

theorem independent (bad : G.maxDegree ≤ G.kDominationNumber 2)
    {x y : α} (hx : x ∈ T.U) (hy : y ∈ T.U) : ¬ G.Adj x y := by
  intro e
  refine (not_lt_of_ge bad) (Q.exchange (card_erase_lt_of_mem hx) ?_)
  intro z hz out
  have eq : z = x := by
    by_contra n
    exact out (mem_erase.mpr ⟨n,hz⟩)
  subst z
  exact ⟨y,mem_erase.mpr ⟨e.ne.symm,hy⟩,(C.memA.mp (Q.ua hy)).ne,e⟩

theorem sparse (bad : G.maxDegree ≤ G.kDominationNumber 2) {x y z : α}
    (hx : x ∈ T.U) (hy : y ∈ T.U) (nz : z ≠ C.u) (ax : G.Adj x z) (ay : G.Adj y z) :
    x = y := by
  by_contra ne
  let Z := insert z ((T.U.erase x).erase y)
  have size : Z.card < T.U.card := by
    have n := mem_erase.mpr ⟨Ne.symm ne,hy⟩
    have l := card_insert_le z ((T.U.erase x).erase y)
    rw [card_erase_of_mem n,card_erase_of_mem hx] at l
    have := C.large
    have := T.cardU
    unfold Z
    omega
  refine (not_lt_of_ge bad) (Q.exchange size ?_)
  intro t ht out
  refine ⟨z,mem_insert_self _ _,nz,?_⟩
  by_cases tx : t = x
  · exact tx ▸ ax
  by_cases ty : t = y
  · exact ty ▸ ay
  exact (out (mem_insert_of_mem (mem_erase.mpr ⟨ty,mem_erase.mpr ⟨tx,ht⟩⟩))).elim

theorem sees_peak (bad : G.maxDegree ≤ G.kDominationNumber 2) {x : α} (hx : x ∈ T.U) :
    ∃ y ∈ F.W, y ∈ maxLayer G ∧ G.Adj x y := by
  obtain ⟨y,hy,yu,xy⟩ := C.alternative (Q.ua hx)
  have yv : y ≠ C.v := fun e => C.vn (e ▸ hy)
  have yl : y ≠ C.l := fun e => C.ln (e ▸ hy)
  have ns : y ≠ T.s := fun e => F.silent (Q.ur hx) T.sp (e ▸ xy)
  have nr : y ≠ T.r := fun e => F.silent (Q.ur hx) T.rp (e ▸ xy)
  have yd : y ∉ F.D :=
    fun h => Q.independent bad hx (T.memU.mpr ⟨ns,nr,yl,h⟩) xy
  exact ⟨_,F.memW.mpr ⟨yv,yu,yd⟩,hy,xy⟩

theorem image (bad : G.maxDegree ≤ G.kDominationNumber 2) :
    ∃ M ⊆ F.W, M.card = T.U.card ∧
      (∀ y ∈ M, y ∈ maxLayer G ∧ ∃ x ∈ T.U, G.Adj x y) ∧
      (∀ x ∈ T.U, ∃ y ∈ M, G.Adj x y) := by
  have h : ∀ x, ∃ y, x ∈ T.U → y ∈ F.W ∧ y ∈ maxLayer G ∧ G.Adj x y := by
    intro x
    by_cases hx : x ∈ T.U
    · obtain ⟨y,hy⟩ := Q.sees_peak bad hx
      exact ⟨y,fun _ => hy⟩
    exact ⟨x,fun a => (hx a).elim⟩
  choose f hf using h
  have inj : Set.InjOn f T.U := by
    intro x hx y hy heq
    obtain ⟨w,_,e⟩ := hf x hx
    exact Q.sparse bad hx hy (F.memW.mp w).2.1 e (heq ▸ (hf y hy).2.2)
  refine ⟨T.U.image f,?_,card_image_of_injOn inj,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (hf x hx).1
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact ⟨(hf x hx).2.1,x,hx,(hf x hx).2.2⟩
  intro x hx
  exact ⟨f x,mem_image_of_mem f hx,(hf x hx).2.2⟩

end Axis.Frame.Tight.Corner
#print axioms Axis.Frame.Tight.Corner.exchange
#print axioms Axis.Frame.Tight.Corner.image
end Global402
