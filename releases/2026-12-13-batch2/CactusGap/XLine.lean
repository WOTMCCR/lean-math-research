module
public import XArm

@[expose] public section
namespace CGap
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U D S T : Finset V}
  {x y r : V} {k : V → Ink} {C : Ring G} {n i j : ℕ} {w b : V → Bool} {s : Sig}

variable [DecidableRel G.Adj]

lemma Ring.root_filter (hc : SeparatedCycles G) (C : Ring G) :
    C.pathSet.filter (G.Adj (C.vertex 0)) = {C.tailAt 0,C.tailAt (C.n-2)} := by
  obtain ⟨tag,ht⟩ := get_labels hc C
  have h := C.size
  have e1 : C.vertex (left C.n 0) = C.tailAt (C.n-2) := by
    simp [left,Ring.tailAt,show C.n-2+1=C.n-1 by omega]
  have e2 : C.vertex (right C.n 0) = C.tailAt 0 := by rw [C.next_zero];rfl
  ext v
  simp only [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hv,ha⟩
    have he := ht.on_cycle C.zero_lt (C.path_sub hv) ha
    rwa [e1,e2,or_comm] at he
  · rintro (rfl|rfl)
    · exact ⟨Ring.path_mem (by omega),C.first_edge⟩
    · exact ⟨Ring.path_mem le_rfl,e1 ▸ C.prev C.zero_lt⟩

lemma Ring.root_degree (hc : SeparatedCycles G) (C : Ring G) :
    deg G C.pathSet (C.vertex 0) = 2 := by
  rw [deg,C.root_filter hc,card_pair C.end_ne]

lemma Ring.root_pay (hc : SeparatedCycles G) (C : Ring G) (w : V → Bool) :
    coins G C.pathSet w (C.vertex 0) = pairHelp (w ∘ C.tailAt) (C.n-2) := by
  rw [coins,C.root_filter hc,sum_pair C.end_ne];rfl

lemma LastRing.filter (hc : SeparatedCycles G) (h : LastRing C U) (hi : i ≤ C.n-2) :
    U.filter (G.Adj (C.tailAt i)) =
      {C.vertex (left C.n (i+1)),C.vertex (right C.n (i+1))} := by
  obtain ⟨tag,ht⟩ := get_labels hc C
  have hi' := Ring.path_lt hi
  ext v
  simp only [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hv,ha⟩
    have hm : v ∈ C.verts := by
      by_contra he
      exact h.2 _ hi' (by omega) ⟨v,hv,he,ha⟩
    exact ht.on_cycle hi' hm ha
  · rintro (rfl|rfl)
    · exact ⟨h.1 (C.mem (left_lt hi')),C.prev hi'⟩
    · exact ⟨h.1 (C.mem (right_lt hi')),C.edge _ hi'⟩

lemma LastRing.degree (hc : SeparatedCycles G) (h : LastRing C U)
    (hx : x ∈ C.pathSet) : deg G U x = 2 := by
  obtain ⟨i,hi,rfl⟩ := Ring.from_path hx
  have hi' := Ring.path_lt hi
  rw [deg,h.filter hc hi,card_pair (C.ne (left_lt hi') (right_lt hi') (left_ne_right C.size hi'))]

lemma LastRing.pay (hc : SeparatedCycles G) (h : LastRing C U) (hi : i ≤ C.n-2)
    (w : V → Bool) : coins G U w (C.tailAt i) =
      (if i = 0 then lamp (w (C.vertex 0)) else lamp (w (C.tailAt (i-1)))) +
      (if i = C.n-2 then lamp (w (C.vertex 0)) else lamp (w (C.tailAt (i+1)))) := by
  have hi' := Ring.path_lt hi
  rw [coins,h.filter hc hi,sum_pair (C.ne (left_lt hi') (right_lt hi') (left_ne_right C.size hi'))]
  apply congrArg₂ Nat.add
  · by_cases hi0 : i = 0
    · subst i;rfl
    · rw [ite_eq_right hi0,left,ite_eq_right (by omega),Ring.tailAt,
        show i+1-1 = i-1+1 by omega]
  · by_cases hi1 : i = C.n-2
    · rw [ite_eq_left hi1,right,ite_eq_right (by omega)]
    · rw [ite_eq_right hi1,right,ite_eq_left (by omega),Ring.tailAt]

omit [DecidableEq V] in
lemma side_lamp (a : Bool) : (side a).lamp = lamp a := by cases a <;> rfl

lemma LastRing.safe (hc : SeparatedCycles G) (h : LastRing C U) :
    Safe G U C.pathSet k w ↔ Valid (word C k) (w ∘ C.tailAt) (C.n-2)
       (side (w (C.vertex 0))) (side (w (C.vertex 0))) := by
  have hn : side (w (C.vertex 0)) ≠ .fixed := by cases w (C.vertex 0) <;> decide
  constructor
  · intro hw i hi he
    have ht := hw _ (Ring.path_mem hi) he
    rw [h.pay hc hi] at ht
    refine ⟨fun _ => hn,fun _ => hn,?_⟩
    rw [side_lamp]
    exact ht.2
  · intro hw x hx he
    obtain ⟨i,hi,rfl⟩ := Ring.from_path hx
    have hu := (hw i hi he).2.2
    rw [side_lamp] at hu
    rw [h.pay hc hi]
    refine ⟨?_,hu⟩
    intro hl
    change word C k i = .lock at hl
    rw [hl,Ink.owed] at hu
    simp only [lamp] at hu
    split_ifs at hu <;> omega

omit [DecidableRel G.Adj] in
lemma Ring.off (C : Ring G) (w : V → Bool) :
    off C.pathSet w = dots (w ∘ C.tailAt) (C.n-2) := by
  rw [CGap.off,pathSet,sum_image C.tail_on];rfl

omit [DecidableRel G.Adj] in
lemma Ring.color_back (C : Ring G) (w : V → Bool) (b : ℕ → Bool) :
    ∃ w' : V → Bool, (∀ x ∉ C.pathSet, w' x = w x) ∧
      ∀ i ≤ C.n-2, (w' ∘ C.tailAt) i = b i := by
  classical
  let w' := fun x => if h : ∃ i ≤ C.n-2, x = C.tailAt i then b h.choose else w x
  refine ⟨w',?_,?_⟩
  · intro x hx
    have hne : ¬ ∃ i ≤ C.n-2, x = C.tailAt i := by
      rintro ⟨i,hi,rfl⟩; exact hx (Ring.path_mem hi)
    exact dite_eq_right hne
  · intro i hi
    have he : ∃ j ≤ C.n-2, C.tailAt i = C.tailAt j := ⟨i,hi,rfl⟩
    simp only [Function.comp_apply,w',dite_eq_left he]
    exact congrArg b (Ring.tail_inj hi he.choose_spec.1 he.choose_spec.2).symm

end CGap
