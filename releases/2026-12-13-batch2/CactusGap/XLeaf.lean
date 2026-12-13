module
public import GapTools
public import XSep

@[expose] public section
namespace CGap
open Finset SimpleGraph


variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U H S : Finset V} {x y r : V}

def Tip (G : SimpleGraph V) (U : Finset V) (x : V) : Prop :=
  (∃ y r, Thin G U y r ∧ y ≠ x) ∨
  (∃ C : Ring G, LastRing C U ∧ ∀ i < C.n, i ≠ 0 → C.vertex i ≠ x)

lemma tree_tip (hu : Joined G U) (hx : x ∈ U) (hn : 1 < U.card)
    (h : ∀ C : Ring G, ¬ C.verts ⊆ U) : Tip G U x := by
  classical
  let T := U.powerset.filter (fun S => x ∈ S ∧ Joined G S ∧ S.card < U.card)
  have ht : T.Nonempty := ⟨{x},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),
    mem_singleton_self _,joined_singleton _ _,by simpa using hn⟩⟩
  obtain ⟨S,hs,hm⟩ := exists_max_image T Finset.card ht
  obtain ⟨hsub,hx',hj,hs'⟩ := mem_filter.mp hs
  have hsu := mem_powerset.mp hsub
  obtain ⟨r,hr,y,hy,hny,ha⟩ := hu.2 S hsu hj.1 (exists_mem_notMem_of_card_lt_card hs')
  have hsub' := insert_subset hy hsu
  have he : insert y S = U := by
    refine eq_of_subset_of_card_le hsub' ?_
    by_contra! he
    have hh := hm _ (mem_filter.mpr ⟨mem_powerset.mpr hsub',mem_insert_of_mem hx',
      hj.insert_vertex hny ⟨r,hr,ha.symm⟩,he⟩)
    rw [card_insert_of_notMem hny] at hh
    omega
  left
  refine ⟨y,r,⟨hy,hsu hr,ha.symm,?_⟩,fun e => hny (e.symm ▸ hx')⟩
  intro z hz hz'
  rw [← he] at hz
  have hzs := (mem_insert.mp hz).resolve_left hz'.ne.symm
  by_contra hne
  obtain ⟨P⟩ := hj.spine hzs hr
  exact h _ (Subset.trans (P.close_sub hne hny ha hz') hsub')

lemma lift_tip (ht : Tip G H r) (hs : H ⊆ U) (hc : ClosedOff G U H r)
    (hx : x ∉ H) : Tip G U x := by
  rcases ht with ⟨y,z,⟨hy,hz,ha,he⟩,hne⟩|⟨C,⟨hh,hn⟩,hfix⟩
  · exact .inl ⟨y,z,⟨hs hy,hs hz,ha,fun v hv had => he _ (hc y hy hne v hv had) had⟩,
      fun e => hx (e ▸ hy)⟩
  · right
    refine ⟨C,⟨Subset.trans hh hs,?_⟩,fun i hi _ e => hx (e ▸ hh (C.mem hi))⟩
    rintro i hi hi' ⟨v,hv,hv',had⟩
    exact hn _ hi hi' ⟨v,hc _ (hh (C.mem hi)) (hfix _ hi hi') v hv had,hv',had⟩

lemma get_tip (hG : SeparatedCycles G) (hu : Joined G U)
    (hx : x ∈ U) (hn : 1 < U.card) : Tip G U x := by
  induction U using Finset.strongInductionOn generalizing x with
  | _ U ih =>
    by_cases cyc : ∃ C : Ring G, C.verts ⊆ U
    · obtain ⟨C,hs⟩ := cyc
      obtain ⟨tag,ht⟩ := get_labels hG C
      let j := tag x
      have hj : j < C.n := ht.lt _
      by_cases other : ∃ i < C.n, i ≠ j ∧ C.occupied U i
      · obtain ⟨i,hi,hij,y,hy,hout,ha⟩ := other
        have hxn : x ∉ fiber U tag i := fun e => hij (mem_fiber.mp e).2.symm
        have hstrict := (ssubset_iff_of_subset (fiber_sub (U:=U) (tag:=tag) (i:=i))).mpr
          ⟨_,hx,hxn⟩
        have hr := ht.root hs hi
        have hy' := ht.external_mem hy hout hi ha
        have h2 := one_lt_card.mpr ⟨_,hr,_,hy',ha.ne⟩
        exact lift_tip (ih _ hstrict (ht.joined hu hs hi) hr h2) fiber_sub (ht.closed _ _) hxn
      · right
        let D := C.rotate j hj
        have hv : D.verts = C.verts := C.rotate_verts hj
        have hzero : turn C.n j 0 = j := by simp [turn,hj]
        have ho (i : ℕ) (hi : i < C.n) (hne : i ≠ 0) : turn C.n j i ≠ j := by
          intro e
          exact hne (turn_inj hj hi C.zero_lt (e.trans hzero.symm))
        refine ⟨D,⟨by rwa [hv],?_⟩,?_⟩
        · intro i hi hn' hocc
          exact other ⟨_,turn_lt hj hi,ho i hi hn',(C.rotate_occupied hj i).mp hocc⟩
        · intro i hi hn' he
          apply ho _ hi hn'
          have ht' := ht.fix _ (turn_lt hj hi)
          change C.vertex (turn C.n j i) = x at he
          rw [he] at ht'
          exact ht'.symm
    · exact tree_tip hu hx hn (fun C hc => cyc ⟨C,hc⟩)

end CGap
