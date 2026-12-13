module
public import OBill
public import OCut

@[expose] public section
namespace Gap.Order
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

structure Split (S A B : Finset V) : Prop where
  dis : Disjoint A B
  join : A ∪ B = S
  left : A.Nonempty
  right : B.Nonempty

def Tight (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (t : ℕ) : Prop :=
  ∀ A B, Split S A B → t ≤ edgesBetween G A B

lemma Split.flip (h : Split S A B) : Split S B A :=
  ⟨h.dis.symm,(union_comm _ _).trans h.join,h.right,h.left⟩

lemma Split.sub (h : Split S A B) : A ⊆ S := by rw [← h.join];exact subset_union_left

lemma Split.lt (h : Split S A B) : A.card < S.card := by
  rw [← h.join,card_union_of_disjoint h.dis]
  exact Nat.lt_add_of_pos_right (card_pos.mpr h.right)

lemma Tight.of_connected [Fintype V] (hG : G.Connected) :
    Tight G univ 1 := by
  intro A B hs
  obtain ⟨v,hv⟩ := hs.right
  obtain ⟨x,hx,y,hy,a⟩ := crossing hG hs.left ⟨v,Finset.disjoint_right.mp hs.dis hv⟩
  have h : y ∈ A ∪ B := hs.join.symm ▸ mem_univ y
  exact edges_pos.mpr ⟨x,hx,y,(mem_union.mp h).resolve_left hy,a⟩

lemma Tight.degree {j : ℕ} (h : Tight G S j) (hn : 1 < S.card) (hx : x ∈ S) :
    j ≤ inside G S x := by
  have hd : Disjoint {x} (S.erase x) := disjoint_singleton_left.mpr (notMem_erase x S)
  have hn' : (S.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hx];omega)
  have hs : Split S {x} (S.erase x) :=
    ⟨hd,by simp [insert_erase hx],singleton_nonempty _,hn'⟩
  have hb := h _ _ hs
  rw [edges_single] at hb
  exact hb.trans (inside_mono (erase_subset _ _) x)

lemma Tight.sub {j : ℕ} (h : Tight G S j) (hR : R ⊆ S) (hne : R.Nonempty)
    (hpr : ∃ x ∈ S, x ∉ R) : j ≤ edgesBetween G R (S \ R) := by
  obtain ⟨x,hx,hx'⟩ := hpr
  exact h _ _ ⟨disjoint_sdiff_self_right,union_sdiff_of_subset hR,hne,⟨x,mem_sdiff.mpr ⟨hx,hx'⟩⟩⟩

omit [DecidableEq V] in
lemma no_cut (h0 : edgesBetween G A B = 0) :
    ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y := by
  intro x hx y hy h
  have := edges_pos.mpr ⟨x,hx,y,hy,h⟩
  omega

lemma size_union_lower (hd : Disjoint A B) (h0 : edgesBetween G A B = 0) :
    size G k A + size G k B ≤ size G k (A ∪ B) := by
  obtain ⟨X,hX,hf,hc⟩ := optimal G k A
  obtain ⟨Y,hY,hg,he⟩ := optimal G k B
  rw [← hc,← he]
  exact union_free (hX.trans subset_union_left) (hY.trans subset_union_right)
    (Disjoint.mono hX hY hd) hf hg (fun _ hx _ hy => no_cut h0 _ (hX hx) _ (hY hy))

lemma phi_union_le {w : ℕ → ℤ} {a b : ℤ} (hb : 0 ≤ b) (hd : Disjoint A B)
    (h0 : edgesBetween G A B = 0) :
    phi G k w a b (A ∪ B) ≤ phi G k w a b A + phi G k w a b B := by
  rw [phi_union _ _ _ hd,h0,Nat.cast_zero,mul_zero,sub_zero]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hb
    (sub_nonpos.mpr (by exact_mod_cast size_union_lower (k:=k) hd h0)))

lemma off_neighbors (hx : x ∈ S) :
    edgesBetween G (S.erase x) (S \ S.erase x) = inside G S x := by
  have he : S \ S.erase x = {x} := by
    ext z; by_cases hz : z = x <;> simp [hz,hx]
  rw [he,edges_comm,edges_single]
  have h := inside_erase G hx x
  simpa only [G.loopless.irrefl x,ite_false,zero_add] using h

lemma discharge_splits {p : Finset V → Prop} (S : Finset V)
    (good : ∀ A ⊆ S, Tight G A 1 → p A)
    (sums : ∀ A B, A ∪ B ⊆ S → Disjoint A B → edgesBetween G A B = 0 → p A → p B → p (A ∪ B)) :
    p S := by
  suffices hp : ∀ A ⊆ S, p A from hp S (Subset.refl _)
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro hs
    by_cases hh : Tight G A 1
    · exact good A hs hh
    unfold Tight at hh
    push Not at hh
    obtain ⟨X,Y,hxy,h0⟩ := hh
    have hx : X ⊂ A := ssubset_iff_of_subset hxy.sub |>.mpr (by
      obtain ⟨z,hz⟩ := hxy.right
      exact ⟨z,hxy.flip.sub hz,Finset.disjoint_right.mp hxy.dis hz⟩)
    have hy : Y ⊂ A := ssubset_iff_of_subset hxy.flip.sub |>.mpr (by
      obtain ⟨z,hz⟩ := hxy.left
      exact ⟨z,hxy.sub hz,Finset.disjoint_left.mp hxy.dis hz⟩)
    rw [← hxy.join]
    exact sums X Y (by rw [hxy.join]; exact hs) hxy.dis (by omega)
      (ih X hx (hxy.sub.trans hs)) (ih Y hy (hxy.flip.sub.trans hs))

end Gap.Order
