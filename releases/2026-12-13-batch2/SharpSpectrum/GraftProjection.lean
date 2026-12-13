module
public import TipGraft

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U D : Finset V}
  {x y v w : V} {t : Bool}

namespace Fresh4

variable (F : Fresh4 U)

abbrev dnD (D : Finset V) := D.erase F.d
abbrev dmD (D : Finset V) := (F.dnD D).erase F.c
abbrev dlD (D : Finset V) := (F.dmD D).erase F.b
abbrev origin (D : Finset V) := (F.dlD D).erase F.a

lemma dnS (hd : D ⊆ F.W) : F.dnD D ⊆ F.N := erase_keep F.hd hd
lemma dmS (hd : D ⊆ F.W) : F.dmD D ⊆ F.M := erase_keep F.hc (F.dnS hd)
lemma dlS (hd : D ⊆ F.W) : F.dlD D ⊆ F.L := erase_keep F.hb (F.dmS hd)
lemma originS (hd : D ⊆ F.W) : F.origin D ⊆ U := erase_keep F.ha (F.dlS hd)

lemma hit_b (hu : y ∈ U) (hd : AllSeen (F.update G x y t) F.W D) :
    F.a ∈ F.dlD D ∨ F.c ∈ F.dnD D := by
  have hn : Sees (F.GC G x) (F.dnD D) F.b := by
    rcases see_restrict F.hd F.bN hd.1 (hd.2 F.b (mem_insert_of_mem F.bN)) with h|⟨h,_⟩
    · exact h
    rcases F.mem_end.mp h with e|⟨_,e⟩
    · exact ((diff_fresh F.bM F.hc) e).elim
    · exact ((diff_fresh hu F.bn) e.symm).elim
  rcases see_restrict F.hc F.bM (F.dnS hd.1) hn with h|⟨_,h⟩
  · obtain ⟨a,ha,hh⟩ := see_new F.hb (F.dmS hd.1) h
    exact .inl (mem_singleton.mp ha ▸ hh)
  exact .inr h

lemma hit_c (hd : AllSeen (F.update G x y t) F.W D) :
    F.b ∈ F.dmD D ∨ F.d ∈ D := by
  rcases see_restrict F.hd F.cN hd.1 (hd.2 F.c (mem_insert_of_mem F.cN)) with h|⟨_,h⟩
  · obtain ⟨b,hb,hh⟩ := see_new F.hc (F.dnS hd.1) h
    exact .inl (mem_singleton.mp hb ▸ hh)
  exact .inr h

lemma hit_a (hu : y ∈ U) (hd : AllSeen (F.update G x y t) F.W D) :
    x ∈ F.origin D ∨ F.b ∈ F.dmD D := by
  have hn : Sees (F.GC G x) (F.dnD D) F.a := by
    rcases see_restrict F.hd F.aN hd.1 (hd.2 F.a (mem_insert_of_mem F.aN)) with h|⟨h,_⟩
    · exact h
    rcases F.mem_end.mp h with e|⟨_,e⟩
    · exact ((diff_fresh F.aM F.hc) e).elim
    · exact ((diff_fresh hu F.ha) e.symm).elim
  have hm : Sees (F.GB G x) (F.dmD D) F.a :=
    (see_restrict F.hc F.aM (F.dnS hd.1) hn).resolve_right
      (fun h => diff_fresh F.aL F.hb (mem_singleton.mp h.1))
  rcases see_restrict F.hb F.aL (F.dmS hd.1) hm with h|⟨_,h⟩
  · obtain ⟨a,ha,hh⟩ := see_new F.ha (F.dlS hd.1) h
    exact .inl (mem_singleton.mp ha ▸ hh)
  exact .inr h

lemma hit_d (hu : y ∈ U) (hd : AllSeen (F.update G x y t) F.W D) :
    y ∈ F.origin D ∨ F.c ∈ F.dnD D := by
  obtain ⟨a,ha,hh⟩ := see_new F.hd hd.1 (hd.2 _ F.dW)
  rcases F.mem_end.mp ha with e|⟨_,e⟩
  · exact .inr (e ▸ hh)
  · subst a
    exact .inl (mem_erase.mpr ⟨diff_fresh hu F.ha,mem_erase.mpr
      ⟨diff_fresh hu F.bn,mem_erase.mpr ⟨diff_fresh hu F.cn,hh⟩⟩⟩)

lemma hit_old (hv : v ∈ U) (hd : AllSeen (F.update G x y t) F.W D) :
    Sees G (F.origin D) v ∨ (v = x ∧ F.a ∈ F.dlD D) ∨
      (v = y ∧ t = true ∧ F.d ∈ D) := by
  rcases see_restrict F.hd (F.subN hv) hd.1 (hd.2 _ (F.subW hv)) with hn|⟨h,h'⟩
  · have hm : Sees (F.GB G x) (F.dmD D) v :=
      (see_restrict F.hc (F.subM hv) (F.dnS hd.1) hn).resolve_right
        (fun h => diff_fresh hv F.bn (mem_singleton.mp h.1))
    have hl : Sees (F.GA G x) (F.dlD D) v :=
      (see_restrict F.hb (F.subL hv) (F.dmS hd.1) hm).resolve_right
        (fun h => diff_fresh hv F.ha (mem_singleton.mp h.1))
    rcases see_restrict F.ha hv (F.dlS hd.1) hl with h|⟨h,h'⟩
    · exact .inl h
    · exact .inr (.inl ⟨mem_singleton.mp h,h'⟩)
  · obtain ⟨ht,he⟩ := (F.mem_end.mp h).resolve_left (diff_fresh hv F.cn)
    exact .inr (.inr ⟨he,ht,h'⟩)

variable [DecidableRel G.Adj]

lemma price_y (hx : x ∈ U) (hy : y ∈ U) (hxy : G.Adj x y) (hl : inside G U x = 1)
    (hd : AllSeen (F.update G x y t) F.W D) :
    1 + (if y ∈ F.origin D then 0 else 1) ≤
      (if F.a ∈ F.dlD D then 1 else 0) + if F.c ∈ F.dnD D then 1 else 0 := by
  by_cases h : y ∈ F.origin D
  · rcases F.hit_b hy hd with h'|h' <;> split_ifs <;> omega
  · have ha : F.a ∈ F.dlD D := by
      rcases F.hit_old hx hd with ⟨w,hw,hxw⟩|⟨_,ha⟩|⟨e,_⟩
      · exact (h (one_at hl (F.originS hd.1 hw) hy hxw hxy ▸ hw)).elim
      · exact ha
      · exact (hxy.ne e).elim
    have hc := (F.hit_d hy hd).resolve_left h
    simp [ha,hc,h]

omit [DecidableRel G.Adj] in
lemma price_x (hy : y ∈ U) (hd : AllSeen (F.update G x y t) F.W D) :
    1 + (if t = true ∧ F.d ∈ D ∧ x ∉ F.origin D then 1 else 0) ≤
      (if F.b ∈ F.dmD D then 1 else 0) + if F.d ∈ D then 1 else 0 := by
  split
  · next h =>
    have hb := (F.hit_a hy hd).resolve_left h.2.2
    simp [hb,h.2.1]
  · rcases F.hit_c hd with h'|h' <;> split_ifs <;> omega


/-- The two repairs use disjoint credit pairs, so they can be paid at once. -/
lemma project (hx : x ∈ U) (hy : y ∈ U) (hxy : G.Adj x y) (hl : inside G U x = 1)
    (hd : AllSeen (F.update G x y t) F.W D) :
    ∃ E, AllSeen G U E ∧ E.card + 2 ≤ D.card := by
  let H := if t = true ∧ F.d ∈ D then insert x (F.origin D) else F.origin D
  have hH : H ⊆ U := by
    unfold H
    split
    · exact insert_subset hx (F.originS hd.1)
    · exact F.originS hd.1
  have hsub : F.origin D ⊆ H := by
    unfold H
    split
    · exact subset_insert _ _
    · exact Subset.refl _
  refine ⟨insert y H,⟨insert_subset hy hH,?_⟩,?_⟩
  · intro v hv
    rcases F.hit_old hv hd with h|⟨e,_⟩|⟨e,ht,hd⟩
    · exact sees_mono h (Subset.trans hsub (subset_insert _ _))
    · subst v;exact ⟨_,mem_insert_self _ _,hxy⟩
    · subst v
      have hm : x ∈ H := by simp [H,ht,hd]
      exact ⟨_,mem_insert_of_mem hm,hxy.symm⟩
  · have hi : H.card = (F.origin D).card +
        (if t = true ∧ F.d ∈ D ∧ x ∉ F.origin D then 1 else 0) := by
      by_cases hh : t = true ∧ F.d ∈ D
      · by_cases h : x ∈ F.origin D
        · simp [H,hh,h]
        simp [H,hh,h,card_insert_of_notMem h]
      · rw [show H = F.origin D by exact ite_eq_right hh]
        have hk : ¬(t = true ∧ F.d ∈ D ∧ x ∉ F.origin D) := fun h => hh ⟨h.1,h.2.1⟩
        rw [ite_eq_right hk,add_zero]
    have hj : (insert y H).card ≤ H.card + (if y ∈ F.origin D then 0 else 1) := by
      by_cases h : y ∈ F.origin D
      · simp [h,hsub h]
      · rw [ite_eq_right h]
        exact card_insert_le _ _
    have h₀ := F.price_y hx hy hxy hl hd
    have h₁ := F.price_x hy hd
    have h₂ := erase_loss D F.d
    have h₃ := erase_loss (F.dnD D) F.c
    have h₄ := erase_loss (F.dmD D) F.b
    have h₅ := erase_loss (F.dlD D) F.a
    dsimp only [origin,dlD,dmD,dnD] at hi hj h₀ h₁ h₃ h₄ h₅
    omega

end Fresh4
end Equality
