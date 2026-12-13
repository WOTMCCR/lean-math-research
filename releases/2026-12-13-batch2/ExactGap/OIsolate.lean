module
public import OThree

@[expose] public section
namespace Gap.Order.Three
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {n : ℕ}

def Avoid (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (x : V) (A : Finset V) : Prop :=
  ∃ U ⊆ A, Fits G k U ∧ U.card = size G k A ∧ inside G U x = 0

lemma Avoid.sum (ha : Avoid G k x A) (hb : Avoid G k x B) (hd : Disjoint A B)
    (h0 : edgesBetween G A B = 0) : Avoid G k x (A ∪ B) := by
  obtain ⟨U,hU,hf,hu,h₁⟩ := ha
  obtain ⟨W,hW,hg,hw,h₂⟩ := hb
  have hs := Disjoint.mono hU hW hd
  refine ⟨U ∪ W,union_subset_union hU hW,opt_disjoint hd h0 hU hW hf hg,?_,?_⟩
  · rw [card_union_of_disjoint hs,hu,hw]
    exact le_antisymm (size_union_lower hd h0) (size_union_upper _ _ _ _)
  · rw [inside_union _ hs,h₁,h₂]

omit [DecidableEq V] in
lemma one_unique (h1 : inside G A x = 1) (hy : y ∈ A) (a : G.Adj x y) (hz : z ∈ A)
    (b : G.Adj x z) : z = y := by
  by_contra he
  have h : 1 < inside G A x := one_lt_card.mpr
    ⟨z,mem_filter.mpr ⟨hz,b⟩,y,mem_filter.mpr ⟨hy,a⟩,he⟩
  omega

lemma avoid_after (ih : IH G n) (h : Tight G S 1) (hS : S.card ≤ n)
    (hv : Valid G k S) (hx : x ∈ S)
    (hc : 4*(inside G S x:ℤ) ≤ val G k (S.erase x) + 3) :
    Avoid G k x (S.erase x) := by
  let p := fun A => Islet G (S.erase x) A →
    val G k A ≤ 4*inside G A x ∧ (4*(inside G A x:ℤ) ≤ val G k A + 3 → Avoid G k x A)
  have goal : p (S.erase x) := by
    apply discharge_splits (p:=p) (G:=G)
    · intro A ha ht hi
      by_cases he : A = ∅
      · subst A
        unfold val
        rw [phi_empty]
        have hh := size_le_card G k ∅
        simp only [card_empty,Nat.le_zero] at hh
        exact ⟨by simp [inside],fun _ => ⟨∅,Subset.refl _,by simp [Fits],by simp [hh],by simp [inside]⟩⟩
      have hpr : ∃ z ∈ S, z ∉ S.erase x := ⟨x,hx,notMem_erase _ _⟩
      have hb := h.boundary (erase_subset _ _) hpr ha (nonempty_iff_ne_empty.mpr he) hi
      have hh : S \ S.erase x = {x} := by
        ext v; by_cases h₁ : v = x <;> simp [h₁,hx]
      rw [hh,edges_comm,edges_single] at hb
      have hlt : A.card < n :=
        (card_le_card ha).trans_lt ((card_erase_lt_of_mem hx).trans_le hS)
      have hA := hv.mono (ha.trans (erase_subset _ _))
      have hF := ih A k hlt hA ht
      refine ⟨by omega,?_⟩
      intro hm
      have h1 : inside G A x = 1 := by omega
      obtain ⟨y,hy,a⟩ := inside_pos_iff.mp hb
      obtain ⟨U,hs,hf,he,hU⟩ := free_point ih ht hlt.le hA hy (by omega)
      exact ⟨U,hs,hf,he,inside_absent (fun z hz b => hU (one_unique h1 hy a (hs hz) b ▸ hz))⟩
    · intro A B _ hd h0 hA hB hi
      obtain ⟨ha₁,ha₂⟩ := hA (hi.part h0)
      obtain ⟨hb₁,hb₂⟩ := hB (hi.part' h0)
      have hf : val G k (A ∪ B) ≤ val G k A + val G k B := phi_union_le (by decide) hd h0
      rw [inside_union _ hd]
      refine ⟨by omega,?_⟩
      intro h'
      exact (ha₂ (by omega)).sum (hb₂ (by omega)) hd h0
  have he := inside_erase G hx x
  simp only [G.loopless.irrefl x,ite_false,zero_add] at he
  exact (goal (.refl _ _)).2 (by rw [he];exact hc)

lemma selected_isolated (ih : IH G n) (h : Tight G S 1) (hS : S.card ≤ n)
    (hv : Valid G k S) (hx : x ∈ S) (hf : size G k (S.erase x) < size G k S)
    (hl : -7 ≤ val G k S) :
    3 ≤ k x ∧ ∃ U ⊆ S, Fits G k U ∧ U.card = size G k S ∧ inside G U x = 0 := by
  have hw := forced ih h hS hv hx hf
  have hk : 3 ≤ k x := by
    unfold wt at hw
    split at hw
    · omega
    split at hw <;> omega
  have hwt : wt (k x) = 14 := by simp [wt,show ¬k x ≤ 1 by omega,show k x ≠ 2 by omega]
  have he : val G k S = val G k (S.erase x) + wt (k x) - 2*2*inside G S x -
      18*((size G k S : ℤ) - size G k (S.erase x)) := phi_erase _ _ _ _ _ hx
  obtain ⟨U,hs,hfit,hc,hx'⟩ := avoid_after ih h hS hv hx (by omega)
  have hn : x ∉ U := fun hm => notMem_erase _ _ (hs hm)
  have hsub : insert x U ⊆ S := insert_subset hx (hs.trans (erase_subset _ _))
  have hh : Fits G k (insert x U) := by
    intro y hy
    rw [inside_insert G hn]
    rcases mem_insert.mp hy with rfl | hy
    · simp only [G.loopless.irrefl _,ite_false,zero_add,hx'];omega
    · rw [ite_eq_right (inside_zero hx' hy),zero_add]
      exact hfit y hy
  have ht := after_erase ih h hS hv hx
  refine ⟨hk,insert x U,hsub,hh,?_,?_⟩
  · rw [card_insert_of_notMem hn];omega
  · rw [inside_insert G hn,ite_eq_right (G.loopless.irrefl x),zero_add,hx']

end Gap.Order.Three
