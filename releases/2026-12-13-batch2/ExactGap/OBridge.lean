module
public import OIsolate

@[expose] public section
namespace Gap.Order.Three
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {n : ℕ}

lemma cut_one (hs : Split S A B) (h : Tight G S 1) (h1 : edgesBetween G A B = 1) :
    Tight G A 1 := by
  intro U W hp
  by_contra! h0
  have need (U W : Finset V) (hh : Split A U W) (hz : edgesBetween G U W = 0) :
      0 < edgesBetween G U B := by
    have hsub : U ⊆ S := hh.sub.trans hs.sub
    obtain ⟨x,hx⟩ := hs.right
    have ht := h.sub hsub hh.left
      ⟨x,hs.flip.sub hx,fun hm => Finset.disjoint_right.mp hs.dis hx (hh.sub hm)⟩
    obtain ⟨u,hu,v,hv,a⟩ := edges_pos.mp ht
    have hv' := mem_sdiff.mp hv
    have hb : v ∈ B := by
      have hv₀ : v ∈ U ∪ W ∪ B := by rw [hh.join,hs.join];exact hv'.1
      exact (mem_union.mp hv₀).resolve_left (fun hm =>
        no_cut hz u hu v ((mem_union.mp hm).resolve_left hv'.2) a)
    exact edges_pos.mpr ⟨u,hu,v,hb,a⟩
  have := need U W hp (by omega)
  have := need W U hp.flip (by rw [edges_comm];omega)
  rw [← hp.join,edges_union _ hp.dis] at h1
  omega

lemma one_rest (h1 : edgesBetween G A B = 1)
    (hx : x ∈ A) (hy : y ∈ B) (a : G.Adj x y) :
    edgesBetween G (A.erase x) B = 0 := by
  have hpos := inside_pos_iff.mpr (show ∃ z ∈ B, G.Adj x z from ⟨y,hy,a⟩)
  unfold edgesBetween at *
  have he := add_sum_erase A (inside G B) hx
  omega

lemma bridge_drop (hs : Split S A B) (h1 : edgesBetween G A B = 1)
    (hx : x ∈ A) (hy : y ∈ B) (a : G.Adj x y) :
    size G k (A.erase x) + size G k B ≤ size G k S := by
  have hS : A.erase x ∪ B ⊆ S := union_subset ((erase_subset _ _).trans hs.sub) hs.flip.sub
  exact (size_union_lower (Disjoint.mono_left (erase_subset _ _) hs.dis)
    (one_rest h1 hx hy a)).trans (size_mono G k hS)

lemma bridge_loss (hs : Split S A B) (h1 : edgesBetween G A B = 1)
    (hx : x ∈ A) (hy : y ∈ B) (a : G.Adj x y) :
    size G k A + size G k B ≤ size G k S + 1 := by
  obtain ⟨U,hu,hf,hc⟩ := optimal G k A
  have h₁ := (hf.mono (erase_subset x U)).le_size (erase_subset_erase x hu)
  have h₂ := bridge_drop (k:=k) hs h1 hx hy a
  have h₃ := card_le_card (show U ⊆ insert x (U.erase x) from by
    intro v hv; by_cases he : v = x <;> simp [he,hv])
  rw [card_insert_of_notMem (notMem_erase _ _)] at h₃
  omega

lemma isolated_side (h1 : edgesBetween G A B = 1) (hx : x ∈ A) (hy : y ∈ B) (a : G.Adj x y)
    (hk : 3 ≤ k x) (hu : U ⊆ A) (hw : W ⊆ B) (hf : Fits G k U) (hi : inside G U x = 0) :
    ∀ v ∈ U, inside G U v + inside G W v + 2 ≤ k v := by
  intro v hv
  by_cases he : v = x
  · subst v
    have := (inside_mono (G:=G) hw x).trans (edge_at hx)
    omega
  have h₀ := one_rest h1 hx hy a
  have := (inside_mono (G:=G) hw v).trans
    (edge_at (G:=G) (B:=B) (mem_erase.mpr ⟨he,hu hv⟩))
  have := hf v hv
  omega

lemma bridge (ih : IH G n) (h : Tight G S 1) (hS : S.card ≤ n)
    (hv : Valid G k S) (hs : Split S A B) (h1 : edgesBetween G A B = 1) :
    val G k S ≤ 4 := by
  have h2 : edgesBetween G B A = 1 := by rw [edges_comm,h1]
  have hA := cut_one hs h h1
  have hB := cut_one hs.flip h h2
  have hvA := hv.mono hs.sub
  have hvB := hv.mono hs.flip.sub
  have ha := hs.lt.trans_le hS
  have hb := hs.flip.lt.trans_le hS
  have va := ih A k ha hvA hA
  have vb := ih B k hb hvB hB
  have hv' := phi_union (G:=G) (k:=k) wt 2 18 hs.dis
  rw [h1,hs.join] at hv'
  change val G k S = val G k A + val G k B - 2 * 2 * ((1:ℕ):ℤ) +
      18 * ((size G k A:ℤ) + size G k B - size G k S) at hv'
  obtain ⟨x,hx,y,hy,a⟩ := edges_pos.mp (show 0 < edgesBetween G A B by omega)
  have hle := bridge_loss (k:=k) hs h1 hx hy a
  by_contra! hf
  have h₁ := bridge_drop (k:=k) hs h1 hx hy a
  have h₂ := bridge_drop (k:=k) hs.flip h2 hy hx a.symm
  have hfA : size G k (A.erase x) < size G k A := by omega
  have hfB : size G k (B.erase y) < size G k B := by omega
  have ha' := forced ih hA ha.le hvA hx hfA
  have hb' := forced ih hB hb.le hvB hy hfB
  have maxw (u : ℕ) : wt u ≤ 14 := by
    unfold wt
    split
    · omega
    split <;> omega
  have := maxw (k x)
  have := maxw (k y)
  obtain ⟨hkx,U,hU,hfu,hcu,hu⟩ := selected_isolated ih hA ha.le hvA hx hfA (by omega)
  obtain ⟨hky,W,hW,hfw,hcw,hw⟩ := selected_isolated ih hB hb.le hvB hy hfB (by omega)
  have := union_bound (hU.trans hs.sub) (hW.trans hs.flip.sub) (Disjoint.mono hU hW hs.dis)
    (isolated_side h1 hx hy a hkx hU hW hfu hu)
    (isolated_side h2 hy hx a.symm hky hW hU hfw hw)
  omega

end Gap.Order.Three
