module
public import ERobust

@[expose] public section
namespace Gap.Order.Three
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {J L : Finset V} {n : ℕ}

lemma inherited (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) : IH G n :=
  fun _ _ _ hv h => bound h hv

lemma bridge_rigid (si : SI G k n) (h : Tight G S 1) (hS : S.card ≤ n)
    (hv : Valid G k S) (hs : Split S A B) (h1 : edgesBetween G A B = 1) :
    3 ≤ val G k S → Rigid G k S := by
  intro ht
  have ih := inherited G n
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
  have he : size G k S = size G k A + size G k B := by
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
  have ra := si A ha hvA hA (by omega)
  have rb := si B hb hvB hB (by omega)
  refine ⟨by have := ra.eq;have := rb.eq;omega,?_,tile_join ra.tiling rb.tiling hs h1,?_⟩
  · intro v hv
    rw [← hs.join] at hv
    exact (mem_union.mp hv).elim (ra.labels v) (rb.labels v)
  · intro J hj hJ
    by_cases hq : edgesBetween G A J ≤ 1
    · exact robust_join ra.robust rb.robust hs.dis h1 he hs.join hj hq hJ
    have ht' := hJ
    rw [← hs.join,edges_union _ hs.dis] at ht'
    exact robust_join rb.robust ra.robust hs.dis.symm h2 (by omega) hs.flip.join hj (by omega) hJ

end Gap.Order.Three

