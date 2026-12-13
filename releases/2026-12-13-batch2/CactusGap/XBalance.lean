module
public import XWeight
public import XRoll

@[expose] public section
namespace CGap
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U D S T : Finset V}
  {x y r : V} {k : V → Ink} {C : Ring G} {n i j : ℕ} {w b : V → Bool} {s : Sig}

variable [DecidableRel G.Adj]

lemma LastRing.charge_paid (hc : SeparatedCycles G) (h : LastRing C U)
    (k : V → Ink) {d : ℕ} (hd : 2 ≤ d) :
    let r := C.vertex 0
    let T := U \ C.pathSet
    faces G U = faces G T + 2*C.n ∧
    weight G U k d + ringLoss C k (deg G T r) d =
      weight G T (newRing C k) d + C.n + d*(turnRing C k).2 +
        (if d = 3 then mark C k else 0) := by
  dsimp only
  have hf := h.block.split 2 (fun _ hx => h.degree hc hx)
  rw [C.root_degree hc,C.path_card] at hf
  have hw := h.block.balance 2 (fun _ hx => h.degree hc hx) k (turnRing C k).1.info.1 d
  rw [C.root_degree hc] at hw
  have he : hot d (turnRing C k).1 = if d = 3 then mark C k else 0 := by
    unfold hot mark
    split_ifs <;> tauto
  have hp := paid_word hd (word C k) (C.n-2) (deg G (U \ C.pathSet) (C.vertex 0)) (k (C.vertex 0))
  have ht := C.size
  have hh : (∑ i ∈ range (C.n-2+1), charge d 2 (word C k i)) =
      ∑ v ∈ C.pathSet, charge d 2 (k v) := by
    rw [Ring.pathSet,sum_image C.tail_on]
    rfl
  rw [hh,show C.n-2+2=C.n by omega] at hp
  rw [← show turnRing C k = scan (word C k) (C.n-2) from rfl] at hp
  rw [he] at hp
  have er := show newRing C k (C.vertex 0) =
      applySig (turnRing C k).1.info.1 (k (C.vertex 0)) from by simp [newRing,repaint]
  unfold ringLoss
  dsimp only
  rw [er]
  unfold newRing
  constructor <;> omega

omit [DecidableEq V] in
lemma finish (k : V → Ink) (x : V) :
    ∃ p, Best G {x} k p ∧ ∀ d, 2 ≤ d →
      2 * (weight G {x} k d + lastLoss (k x)) = faces G {x} + 2*(d*p+1) := by
  have he : ({x} : Finset V).filter (G.Adj x) = ∅ := by
    ext y; simp only [mem_filter,mem_singleton,notMem_empty,iff_false]
    exact fun h => h.2.ne h.1.symm
  have hv (w : V → Bool) : Works G {x} k w ↔ (w x = false → k x = .free) := by
    simp only [Works,mem_singleton,forall_eq,coins,he,sum_empty]
    cases k x <;> simp [Can,Ink.owed]
  refine ⟨if k x = .free then 1 else 0,⟨?_,?_⟩,?_⟩
  · intro w hw
    rw [hv] at hw
    cases h : w x
    · simp [off,h,dim,hw h]
    · simp [off,h,dim]
  · by_cases hk : k x = .free
    · exact ⟨fun _ => false,(hv _).mpr (fun _ => hk),by simp [off,hk,dim]⟩
    · exact ⟨fun _ => true,(hv _).mpr (by simp),by simp [off,hk,dim]⟩
  · intro d hd
    rw [weight,sum_singleton,faces,sum_singleton,deg,he,card_empty]
    cases k x <;> simp [lastLoss,charge]
    omega

lemma Paint.identity (hc : SeparatedCycles G) {z : ℕ} {L : ℕ → ℕ} (h : Paint G U k z L) :
    ∃ p, Best G U k p ∧ ∀ d, 2 ≤ d →
      2*(weight G U k d + L d) = faces G U + 2*(d*p+1+(if d=3 then z else 0)) := by
  induction h with
  | last x k => simpa using finish (G:=G) k x
  | @leaf U x r k z L h _ ih =>
    obtain ⟨p,hp,he⟩ := ih
    refine ⟨p+leafTick (k x),(h.arm k).transfer ?_,?_⟩
    · rwa [sdiff_singleton_eq_erase]
    · intro d hd
      have hh := h.counts k hd
      specialize he d hd
      dsimp only
      rw [Nat.mul_add d]
      omega
  | @ring U C k z L h _ ih =>
    obtain ⟨p,hp,he⟩ := ih
    refine ⟨p+(turnRing C k).2,(h.arm hc k).transfer hp,?_⟩
    intro d hd
    obtain ⟨hf,hw⟩ := h.charge_paid hc k hd
    specialize he d hd
    dsimp only
    rw [Nat.mul_add d]
    split_ifs at * <;> omega

end CGap
