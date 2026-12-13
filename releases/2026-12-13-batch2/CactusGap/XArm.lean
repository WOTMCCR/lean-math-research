module
public import XHelp
public import XBlock

@[expose] public section
namespace CGap
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U D S T : Finset V}
  {x y r : V} {k : V → Ink} {C : Ring G} {n i j : ℕ} {w b : V → Bool} {s : Sig}

def off (S : Finset V) (w : V → Bool) : ℕ := ∑ x ∈ S, dim (w x)

variable [DecidableRel G.Adj]

def coins (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (w : V → Bool) (x : V) : ℕ :=
  ∑ y ∈ U.filter (G.Adj x), lamp (w y)

def Works (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (k : V → Ink) (w : V → Bool) : Prop :=
  ∀ x ∈ U, w x = false → Can (k x) (coins G U w x)

def Best (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : V → Ink) (z : ℕ) : Prop :=
  (∀ w, Works G U k w → off U w ≤ z) ∧ ∃ w, Works G U k w ∧ off U w = z

def Safe (G : SimpleGraph V) [DecidableRel G.Adj] (U D : Finset V)
    (k : V → Ink) (w : V → Bool) : Prop :=
  ∀ x ∈ D, w x = false → Can (k x) (coins G U w x)

structure Arm (G : SimpleGraph V) [DecidableRel G.Adj] (U D : Finset V) (r : V)
    (k : V → Ink) (s : Sig) (p : ℕ) : Prop extends Block G U D r where
  bound : ∀ w, Safe G U D k w → off D w ≤ p
  supply : ∀ w, Safe G U D k w → w r = false → off D w = p →
    s ≠ .force ∧ coins G D w r ≤ s.gift
  keep : ∀ w : V → Bool, w r = true →
    ∃ b, (∀ v ∈ U \ D, b v = w v) ∧ Safe G U D k b ∧ off D b = p
  drop : ∀ w : V → Bool, w r = false → s ≠ .force →
    ∃ b, (∀ v ∈ U \ D, b v = w v) ∧ Safe G U D k b ∧ off D b = p ∧
      s.gift ≤ coins G D b r

omit [DecidableEq V] in
lemma off_eq (he : ∀ v ∈ S, b v = w v) : off S b = off S w :=
  sum_congr rfl (fun v hv => congrArg dim (he v hv))

omit [DecidableEq V] in
lemma coins_eq (he : ∀ v ∈ S, b v = w v) (x : V) : coins G S b x = coins G S w x :=
  sum_congr rfl (fun v hv => congrArg lamp (he v (mem_filter.mp hv).1))

omit [DecidableEq V] in
lemma coins_up (h : ∀ v ∈ S, w v = true → b v = true) (x : V) :
    coins G S w x ≤ coins G S b x := by
  apply sum_le_sum
  intro v hv
  cases e : w v
  · exact Nat.zero_le _
  · rw [h v (mem_filter.mp hv).1 e]

lemma coins_split (hs : D ⊆ U) (x : V) : coins G U w x = coins G (U \ D) w x + coins G D w x := by
  simp only [coins,sum_filter]
  exact (sum_sdiff hs).symm

lemma off_split (hs : D ⊆ U) (w : V → Bool) : off U w = off (U \ D) w + off D w :=
  (sum_sdiff hs).symm

lemma Block.screen (h : Block G U D r) (hx : x ∈ U \ D) (hn : x ≠ r) :
    U.filter (G.Adj x) = (U \ D).filter (G.Adj x) := by
  ext y
  simp only [mem_filter]
  exact ⟨fun ⟨hy,ha⟩ => ⟨h.closed hx hn hy ha,ha⟩,
    fun ⟨hy,ha⟩ => ⟨(mem_sdiff.mp hy).1,ha⟩⟩

lemma Block.old (h : Block G U D r) (hx : x ∈ U \ D) (hn : x ≠ r) (w : V → Bool) :
    coins G U w x = coins G (U \ D) w x := by rw [coins,h.screen hx hn,coins]

variable {p z : ℕ}

lemma Arm.lower (h : Arm G U D r k s p) (hv : Works G (U \ D) (repaint k r s) w) :
    ∃ b, Works G U k b ∧ off U b = off (U \ D) w + p := by
  have hh : ∃ b, (∀ v ∈ U \ D, b v = w v) ∧ Safe G U D k b ∧ off D b = p ∧
      (w r = false → Can (k r) (coins G U b r)) := by
    cases he : w r
    · have ht := hv r h.root he
      rw [repaint,ite_eq_left rfl,can_apply] at ht
      obtain ⟨b,hb,hs,hp,hg⟩ := h.drop w he ht.1
      refine ⟨b,hb,hs,hp,fun _ => ?_⟩
      rw [coins_split h.sub,coins_eq hb]
      exact ht.2.more (Nat.add_le_add_left hg _)
    · obtain ⟨b,hb,hs,hp⟩ := h.keep w he
      exact ⟨b,hb,hs,hp,by simp⟩
  obtain ⟨b,hb,hs,hp,hg⟩ := hh
  refine ⟨b,?_,by rw [off_split h.sub,off_eq hb,hp]⟩
  intro x hx he
  by_cases hdx : x ∈ D
  · exact hs _ hdx he
  have hx' := mem_sdiff.mpr ⟨hx,hdx⟩
  rw [hb _ hx'] at he
  by_cases hxr : x = r
  · subst x;exact hg he
  have ht := hv x hx' he
  rw [repaint,ite_eq_right hxr] at ht
  rwa [h.old hx' hxr,coins_eq hb]

lemma Arm.upper (h : Arm G U D r k s p) (hv : Works G U k w) (hb : Best G (U \ D) (repaint k r s) z) :
    off U w ≤ z + p := by
  have ht : Safe G U D k w := fun x hx => hv x (h.sub hx)
  have ho := h.bound w ht
  have keepOthers (v : V) (hx : v ∈ U \ D) (hn : v ≠ r) (he : w v = false) :
      Can (repaint k r s v) (coins G (U \ D) w v) := by
    rw [repaint,ite_eq_right hn,← h.old hx hn]
    exact hv _ (mem_sdiff.mp hx).1 he
  rw [off_split h.sub]
  by_cases heq : off D w = p
  · have hw : Works G (U \ D) (repaint k r s) w := by
      intro x hx he
      by_cases hn : x = r
      · subst x
        have q := hv r (mem_sdiff.mp h.root).1 he
        have hh := h.supply w ht he heq
        rw [coins_split h.sub] at q
        rw [repaint,ite_eq_left rfl,can_apply]
        exact ⟨hh.1,q.more (Nat.add_le_add_left hh.2 _)⟩
      exact keepOthers x hx hn he
    exact Nat.add_le_add (hb.1 _ hw) ho
  · let b : V → Bool := fun x => if x = r then true else w x
    have hup : ∀ v ∈ U \ D, w v = true → b v = true := by
      intro v _ he; simp [b,he]
    have hw : Works G (U \ D) (repaint k r s) b := by
      intro v hv' he
      have hn : v ≠ r := by rintro rfl;simp [b] at he
      have hl : w v = false := by simpa [b,hn] using he
      exact (keepOthers _ hv' hn hl).more (coins_up hup v)
    have hm := hb.1 _ hw
    have hc : off (U \ D) w ≤ off (U \ D) b + 1 := by
      unfold off
      rw [← add_sum_erase _ _ h.root,← add_sum_erase _ (fun x => dim (b x)) h.root]
      have ee : ∑ x ∈ (U \ D).erase r, dim (w x) = ∑ x ∈ (U \ D).erase r, dim (b x) :=
        sum_congr rfl (fun x hx => by simp [b,(mem_erase.mp hx).1])
      rw [ee]
      have : dim (w r) ≤ 1 := by cases w r <;> decide
      omega
    omega

lemma Arm.transfer (h : Arm G U D r k s p) (hb : Best G (U \ D) (repaint k r s) z) :
    Best G U k (z+p) := by
  obtain ⟨w,hw,he⟩ := hb.2
  obtain ⟨b,hb',he'⟩ := h.lower hw
  exact ⟨fun _ hv => h.upper hv hb,b,hb',by rw [he',he]⟩

end CGap
