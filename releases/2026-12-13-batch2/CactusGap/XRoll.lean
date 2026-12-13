module
public import XLine

@[expose] public section
namespace CGap
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U D S T : Finset V}
  {x y r : V} {k : V → Ink} {C : Ring G} {n i j : ℕ} {w b : V → Bool} {s : Sig}

variable [DecidableRel G.Adj]

lemma LastRing.arm (hc : SeparatedCycles G) (h : LastRing C U) (k : V → Ink) :
    Arm G U C.pathSet (C.vertex 0) k (turnRing C k).1.info.1 (turnRing C k).2 := by
  refine ⟨h.block,?_,?_,?_,?_⟩
  · intro w hw
    rw [C.off]
    exact opt_upper ((h.safe hc).mp hw)
  · intro w hw he he'
    rw [C.off] at he'
    have hv := (h.safe hc).mp hw
    rw [he] at hv
    rw [C.root_pay hc]
    exact grant_upper (show Valid (word C k) (w ∘ C.tailAt) (C.n-2) .dark .dark from hv) he'
  · intro w he
    obtain ⟨b,hv,hb⟩ := opt_retained (word C k) (C.n-2)
    obtain ⟨w',hw,hm⟩ := C.color_back w b
    refine ⟨w',fun x hx => hw _ (mem_sdiff.mp hx).2,?_,?_⟩
    · rw [h.safe hc,hw _ C.zero_off,he]
      exact hv.swap (fun i hi => (hm i hi).symm)
    · rw [C.off,dot_eq hm]; exact hb
  · intro w he hn
    obtain ⟨b,hv,hb,hg⟩ := grant_lower (word C k) (C.n-2) hn
    obtain ⟨w',hw,hm⟩ := C.color_back w b
    refine ⟨w',fun x hx => hw _ (mem_sdiff.mp hx).2,?_,?_,?_⟩
    · rw [h.safe hc,hw _ C.zero_off,he]
      exact hv.swap (fun i hi => (hm i hi).symm)
    · rw [C.off,dot_eq hm]; exact hb
    · rw [C.root_pay hc,pairHelp,hm 0 (by omega),hm _ le_rfl]
      exact hg

end CGap
