module
public import XBalance

@[expose] public section
namespace CGap
open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U D S T : Finset V}
  {x y r : V} {k : V → Ink} {C : Ring G} {n i j : ℕ} {w b : V → Bool} {s : Sig}


variable [Fintype V] [DecidableRel G.Adj]

def keep (w : V → Bool) : Finset V := univ.filter (fun v => w v = true)

omit [DecidableEq V] in
lemma kept (w : V → Bool) (v : V) : v ∈ keep w ↔ w v = true := by simp [keep]

omit [DecidableEq V] in
lemma keep_card (w : V → Bool) : (keep w).card + off univ w = Fintype.card V := by
  rw [keep,card_filter,off,← sum_add_distrib]
  have he (v : V) (_ : v ∈ univ) : (if w v = true then 1 else 0) + dim (w v) = 1 := by
    cases w v <;> simp [dim]
  rw [sum_const_nat he,card_univ,mul_one]

omit [DecidableEq V] in
lemma keep_neighbors (w : V → Bool) (v : V) :
    ((keep w).filter (G.Adj v)).card = coins G univ w v := by
  have he : (keep w).filter (G.Adj v) =
      (univ.filter (G.Adj v)).filter (fun x => w x = true) := by
    ext x; simp [kept,and_comm]
  rw [he,card_filter]
  rfl

omit [DecidableEq V] in
lemma keep_works (w : V → Bool) :
    G.IsKDominating 2 (keep w) ↔ Works G univ (fun _ => .two) w := by
  simp [IsKDominating,Works,kept,keep_neighbors,Can,Ink.owed]

lemma Best.optimal {p : ℕ} (h : Best G univ (fun _ => .two) p) :
    p + G.kDominationNumber 2 = Fintype.card V := by
  obtain ⟨w,hw,ho⟩ := h.2
  have hk := (keep_works w).mpr hw
  have he := keep_card w
  have hle : G.kDominationNumber 2 ≤ (keep w).card := Nat.sInf_le ⟨_,hk,rfl⟩
  have hne : {n | ∃ D : Finset V, G.IsKDominating 2 D ∧ D.card = n}.Nonempty :=
    ⟨_,_,hk,rfl⟩
  obtain ⟨D,hd,hc⟩ := Nat.sInf_mem hne
  change D.card = G.kDominationNumber 2 at hc
  let b (v : V) := decide (v ∈ D)
  have hb : keep b = D := by ext v; simp [kept,b]
  have hl := h.1 b ((keep_works b).mp (hb ▸ hd))
  have h' := keep_card b
  rw [hb] at h'
  omega

end CGap
