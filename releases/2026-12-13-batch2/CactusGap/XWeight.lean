module
public import XThin
public import XCharge

@[expose] public section
namespace CGap
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U D S T : Finset V}
  {x y r : V} {k : V → Ink} {C : Ring G} {n i j : ℕ} {w b : V → Bool} {s : Sig}

variable [DecidableRel G.Adj]

def faces (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  ∑ v ∈ U, deg G U v

def weight (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : V → Ink) (d : ℕ) : ℕ :=
  ∑ v ∈ U, charge d (deg G U v) (k v)

lemma deg_split (hs : D ⊆ U) (v : V) : deg G U v = deg G (U \ D) v + deg G D v := by
  have h : coins G U (fun _ => true) v =
      coins G (U \ D) (fun _ => true) v + coins G D (fun _ => true) v := coins_split hs _
  simpa [coins,lamp,deg] using h

lemma Block.split (h : Block G U D r) (a : ℕ) (ha : ∀ v ∈ D, deg G U v = a) :
    faces G U = faces G (U \ D) + D.card*a + deg G D r := by
  have he : (∑ v ∈ D,deg G U v) = D.card*a := by
    rw [sum_congr rfl ha,sum_const,smul_eq_mul]
  have hh : ∑ v ∈ (U \ D).erase r, deg G U v =
      ∑ v ∈ (U \ D).erase r, deg G (U \ D) v := by
    refine sum_congr rfl (fun v hv => ?_)
    rw [deg,h.screen (mem_erase.mp hv).2 (mem_erase.mp hv).1,deg]
  unfold faces
  rw [← sum_sdiff h.sub,he,← add_sum_erase _ (fun v => deg G U v) h.root,hh,deg_split h.sub,
    ← add_sum_erase _ (fun v => deg G (U \ D) v) h.root]
  omega

lemma Block.balance (h : Block G U D r) (a : ℕ) (ha : ∀ v ∈ D, deg G U v = a)
    (k : V → Ink) (s : Sig) (d : ℕ) :
    weight G U k d + charge d (deg G (U \ D) r) (applySig s (k r)) =
      weight G (U \ D) (repaint k r s) d + (∑ v ∈ D, charge d a (k v)) +
      charge d (deg G (U \ D) r + deg G D r) (k r) := by
  have he : (∑ v ∈ D, charge d (deg G U v) (k v)) = ∑ v ∈ D, charge d a (k v) :=
    sum_congr rfl (fun v hv => by rw [ha v hv])
  have hh : ∑ v ∈ (U \ D).erase r, charge d (deg G U v) (k v) =
      ∑ v ∈ (U \ D).erase r, charge d (deg G (U \ D) v) (repaint k r s v) := by
    refine sum_congr rfl (fun v hv => ?_)
    rw [deg,h.screen (mem_erase.mp hv).2 (mem_erase.mp hv).1,deg,repaint,
      ite_eq_right (mem_erase.mp hv).1]
  unfold weight
  rw [← sum_sdiff h.sub,he,← add_sum_erase _ (fun v => charge d (deg G U v) (k v)) h.root,
    hh,deg_split h.sub,
    ← add_sum_erase _ (fun v => charge d (deg G (U \ D) v) (repaint k r s v)) h.root]
  have er : repaint k r s r = applySig s (k r) := by simp [repaint]
  rw [er]
  omega

omit [DecidableEq V] in
lemma Thin.degree (h : Thin G U x r) : deg G {x} r = 1 ∧
    ∀ v ∈ ({x} : Finset V), deg G U v = 1 := by
  have ht : ({x} : Finset V).filter (G.Adj r) = {x} := by
    ext z
    simp only [mem_filter,mem_singleton]
    exact ⟨And.left,by rintro rfl;exact ⟨rfl,h.2.2.1.symm⟩⟩
  refine ⟨by rw [deg,ht,card_singleton],?_⟩
  intro z hz
  rw [mem_singleton.mp hz,deg,h.filter,card_singleton]

lemma Thin.counts (h : Thin G U x r) (k : V → Ink) {d : ℕ} (hd : 2 ≤ d) :
    faces G U = faces G (U.erase x)+2 ∧
    weight G U k d + leafLoss (deg G (U.erase x) r) (k x) (k r) d =
      weight G (U.erase x) (newLeaf k x r) d + 1 + d*leafTick (k x) := by
  have hf := h.block.split 1 h.degree.2
  have hw := h.block.balance 1 h.degree.2 k (leafSig (k x)) d
  rw [h.degree.1,card_singleton,sdiff_singleton_eq_erase] at hf
  rw [h.degree.1,sum_singleton,sdiff_singleton_eq_erase] at hw
  have hh := leaf_paid hd (deg G (U.erase x) r) (k x) (k r)
  unfold leafLoss newLeaf
  omega

end CGap
