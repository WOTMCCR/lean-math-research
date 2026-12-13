module
public import Branches

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} {G : SimpleGraph V} {U H S A B : Finset V} {r v : V} {b : Bool}

/-- All current targets except the root have a neighbour in A. -/
def Off (G : SimpleGraph V) (r : V) (S A : Finset V) : Prop :=
  ∀ x ∈ S, x ≠ r → Sees G A x

lemma sees_mono (h : Sees G A v) {D : Finset V} (hs : A ⊆ D) : Sees G D v := by
  obtain ⟨x,hx,ha⟩ := h
  exact ⟨x,hs hx,ha⟩

/-- The distinguished set contains r. Depending on b, the set that already
covers the root may be the same (true) or the other one (false). -/
def Mark (G : SimpleGraph V) (r : V) (b : Bool) (A B : Finset V) : Prop :=
  r ∈ A ∧ (b = true → Sees G A r) ∧ (b = false → Sees G B r)

def Marks (G : SimpleGraph V) (r : V) (b : Bool) (A B : Finset V) : Prop :=
  Mark G r b A B ∨ Mark G r b B A

lemma Mark.mono (h : Mark G r b A B) {A' B' : Finset V} (ha : A ⊆ A') (hb : B ⊆ B') :
    Mark G r b A' B' :=
  ⟨ha h.1, fun hh => sees_mono (h.2.1 hh) ha, fun hh => sees_mono (h.2.2 hh) hb⟩

lemma Marks.mono (h : Marks G r b A B) {A' B' : Finset V} (ha : A ⊆ A') (hb : B ⊆ B') :
    Marks G r b A' B' := h.imp (fun hx => hx.mono ha hb) (fun hx => hx.mono hb ha)

lemma Marks.symm (h : Marks G r b A B) : Marks G r b B A := Or.symm h

variable [DecidableEq V]

def Wish (G : SimpleGraph V) (r : V) (H S B : Finset V) : Prop :=
  Off G r S B ∨ ∃ z ∈ H, z ∉ S ∧ Sees G S z ∧ Off G r S (insert z B)

def GrowState (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) (b : Bool)
    (U H S : Finset V) : Prop :=
  ∃ A B : Finset V, A ∪ B = S ∧
    2*(A.card + B.card) ≤ arcs G S + 2*(track G U S + 1) ∧
    Marks G r b A B ∧ Off G r S A ∧ Wish G r H S B

lemma Off.add (h : Off G r S A) (v : V) : Off G r S (insert v A) :=
  fun x hx hne => sees_mono (h x hx hne) (subset_insert _ _)

lemma Off.extend (h : Off G r S A) (hv : Sees G A v) : Off G r (insert v S) A := by
  intro x hx hn
  rcases mem_insert.mp hx with rfl | hx
  · exact hv
  · exact h _ hx hn

omit [DecidableEq V] in
lemma Off.start (G : SimpleGraph V) (r : V) (D : Finset V) : Off G r {r} D :=
  fun _ hx hn => (hn (mem_singleton.mp hx)).elim

variable [DecidableRel G.Adj]

lemma root_ready (hh : H ⊆ U) (hcl : ClosedOff G U H r) (hs : S ⊆ H)
    (hr : r ∈ S) (hvh : v ∈ H) (hv : v ∉ S) (hadj : Sees G S v)
    (hu : A ∪ B = insert v S)
    (hc : 2*(A.card+B.card) ≤ arcs G S + 2*(track G U S+1) + 2)
    (hm : Marks G r b A B) (ha : Off G r (insert v S) A) (hb : Off G r S B) :
    GrowState G r b U H (insert v S) := by
  obtain ⟨x,hx,hvx⟩ := hadj
  have h₁ : 0 < inside G S v := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hvx⟩⟩
  have h₂ := arcs_insert G hv
  have h₃ := track_insert (G:=G) (U:=U) hv
  by_cases hz : ∃ z ∈ H, z ∉ S ∧ G.Adj v z
  · obtain ⟨z,hzh,hz,hvz⟩ := hz
    refine ⟨A,B,hu,by omega,hm,ha,.inr ⟨z,hzh,?_,?_,?_⟩⟩
    · simp [hvz.ne.symm,hz]
    · exact ⟨v,mem_insert_self _ _,hvz.symm⟩
    · exact (hb.add z).extend ⟨z,mem_insert_self _ _,hvz⟩
  have he := inside_restrict (G:=G) (x:=v) (S:=S) (Subset.trans hs hh) (by
    intro w hw hwv
    by_contra hn
    exact hz ⟨w,hcl v hvh (fun e => hv (e.symm ▸ hr)) w hw hwv,hn,hwv⟩)
  refine ⟨A,insert x B,?_,?_,hm.mono (Subset.refl _) (subset_insert _ _),ha,.inl ?_⟩
  · rw [union_insert,hu,insert_eq_of_mem (mem_insert_of_mem hx)]
  · have := card_insert_le x B
    split at h₃ <;> omega
  · exact (hb.add x).extend ⟨x,mem_insert_self _ _,hvx⟩

lemma root_grow (hh : H ⊆ U) (hcl : ClosedOff G U H r) (hH : Joined G H)
    (hs : S ⊆ H) (hr : r ∈ S) (ht : GrowState G r b U H S)
    (hpr : ∃ v ∈ H, v ∉ S) : ∃ v ∈ H, v ∉ S ∧ GrowState G r b U H (insert v S) := by
  obtain ⟨A,B,hu,hc,hm,ha,hb⟩ := ht
  have hv : ∃ v ∈ H, v ∉ S ∧ Sees G S v ∧ Off G r S (insert v B) := by
    rcases hb with hb | hb
    · obtain ⟨x,hx,v,hvh,hv,ha⟩ := hH.2 S hs ⟨r,hr⟩ hpr
      exact ⟨v,hvh,hv,⟨x,hx,ha.symm⟩,hb.add v⟩
    · exact hb
  obtain ⟨v,hvh,hv,hsees,hb'⟩ := hv
  refine ⟨v,hvh,hv,?_⟩
  have hcard := card_insert_le v B
  have he : A ∪ insert v B = insert v S := by rw [union_insert,hu]
  have hm' := hm.mono (Subset.refl A) (subset_insert v B)
  obtain ⟨x,hx,hadj⟩ := hsees
  have he' : Sees G S v := ⟨x,hx,hadj⟩
  rw [← hu] at hx
  rcases mem_union.mp hx with hx | hx
  · exact root_ready hh hcl hs hr hvh hv he' he (by omega) hm'
      (ha.extend ⟨x,hx,hadj⟩) hb'
  · rw [union_comm] at he
    exact root_ready hh hcl hs hr hvh hv he' he (by omega) hm'.symm
      (hb'.extend ⟨x,mem_insert_of_mem hx,hadj⟩) ha

lemma root_start (hh : H ⊆ U) (hcl : ClosedOff G U H r)
    (hr : r ∈ H) (hv : v ∈ H) (ha : G.Adj r v) (b : Bool) :
    GrowState G r b U H {v,r} := by
  have hne : v ∉ ({r} : Finset V) := fun h => ha.ne.symm (mem_singleton.mp h)
  have hadj : Sees G {r} v := ⟨r,mem_singleton_self _,ha.symm⟩
  have ht : {r} ⊆ H := singleton_subset_iff.mpr hr
  cases b
  · refine root_ready hh hcl ht (mem_singleton_self _) hv hne hadj
      (A:={r}) (B:={v}) ?_ ?_ (.inl ?_) ?_ (Off.start _ _ _)
    · ext x; simp [or_comm]
    · simp only [card_singleton]; omega
    · exact ⟨mem_singleton_self _,by simp, fun _ => ⟨v,mem_singleton_self _,ha⟩⟩
    · exact (Off.start _ _ _).extend hadj
  · refine root_ready hh hcl ht (mem_singleton_self _) hv hne hadj
      (A:={v,r}) (B:=∅) ?_ ?_ (.inl ?_) ?_ (Off.start _ _ _)
    · simp
    · rw [card_insert_of_notMem hne,card_singleton,card_empty]; omega
    · exact ⟨mem_insert_of_mem (mem_singleton_self _),
        fun _ => ⟨v,mem_insert_self _ _,ha⟩,by simp⟩
    · exact (Off.start _ _ _).extend (sees_mono hadj (subset_insert _ _))

lemma root_fill (hh : H ⊆ U) (hcl : ClosedOff G U H r) (hH : Joined G H)
    (hr : r ∈ H) (hv : v ∈ H) (ha : G.Adj r v) (b : Bool) :
    GrowState G r b U H H := by
  classical
  let T := H.powerset.filter (fun S => r ∈ S ∧ GrowState G r b U H S)
  have hne : T.Nonempty :=
    ⟨{v,r},mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv (singleton_subset_iff.mpr hr)),
      mem_insert_of_mem (mem_singleton_self _),root_start hh hcl hr hv ha b⟩⟩
  obtain ⟨S,hs,hmax⟩ := exists_max_image T Finset.card hne
  obtain ⟨hsub,hrs,hst⟩ := mem_filter.mp hs
  have ht := mem_powerset.mp hsub
  by_cases he : H ⊆ S
  · rw [Subset.antisymm ht he] at hst;exact hst
  obtain ⟨w,hwh,hw,hw'⟩ := root_grow hh hcl hH ht hrs hst (not_subset.mp he)
  have hm := hmax (insert w S) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hwh ht),mem_insert_of_mem hrs,hw'⟩)
  rw [card_insert_of_notMem hw] at hm
  omega

/-- Two coverings of a rooted branch with a single chosen root membership
and one chosen root coverage; the remaining root coverage comes from the ring. -/
lemma root_pair (hh : H ⊆ U) (hcl : ClosedOff G U H r) (hH : Joined G H)
    (hr : r ∈ H) (hv : v ∈ H) (ha : G.Adj r v) (b : Bool) :
    ∃ A B : Finset V, A ⊆ H ∧ B ⊆ H ∧
      2*(A.card+B.card) ≤ arcs G H + 2*(track G U H+1) ∧
      Mark G r b A B ∧ Off G r H A ∧ Off G r H B := by
  obtain ⟨A,B,hu,hc,hm,hA,hB⟩ := root_fill hh hcl hH hr hv ha b
  have hb : Off G r H B := hB.elim id (by rintro ⟨z,hz,hn,_⟩;exact (hn hz).elim)
  have has : A ⊆ H := by rw [← hu];exact subset_union_left
  have hbs : B ⊆ H := by rw [← hu];exact subset_union_right
  rcases hm with hm|hm
  · exact ⟨A,B,has,hbs,hc,hm,hA,hb⟩
  · exact ⟨B,A,hbs,has,by omega,hm,hb,hA⟩

end Equality

