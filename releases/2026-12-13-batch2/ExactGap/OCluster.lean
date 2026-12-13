module
public import OMarked

@[expose] public section
namespace Gap.Order.Mid
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {n : ℕ}

def Pure (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (S : Finset V) (x : V) : Prop :=
  k x = 4 ∧ inside G S x = 3

instance (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (S : Finset V) (x : V) :
    Decidable (Pure G k S x) := by unfold Pure;infer_instance

structure Center (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ)
    (S : Finset V) (x : V) : Prop where
  mem : x ∈ S
  full : Pure G k S x
  around : ∀ v ∈ hood G S x, Pure G k S v
  far : ∀ v ∈ S, 0 < inside G (hood G S x) v → 4 ≤ k v

omit [DecidableEq V] in
lemma to_arcs (G : SimpleGraph V) [DecidableRel G.Adj] (h : A ⊆ S) (B : Finset V) :
    edgesBetween G A B ≤ edgesBetween G B S := by
  rw [edges_comm]
  exact sum_le_sum fun x _ => inside_mono h x

lemma price_count (h : Valid G k S) (hh : ∀ v ∈ S, 3 ≤ k v) (hf : ∀ v ∈ S, k v ≤ inside G S v + 1)
    (hb : 0 < val 4 G k S) :
    let X := S.filter (Pure G k S)
    let Y := S.filter (fun v => ¬Pure G k S v)
    let L := S.filter (fun v => k v = 3)
    edgesBetween G Y S + 3 * edgesBetween G L S < X.card := by
  have hs := half h hh
  have he (v : V) (hv : v ∈ S) :
      wt 4 (k v) + (if ¬Pure G k S v then (inside G S v:ℤ) else 0) +
        3*(if k v = 3 then (inside G S v:ℤ) else 0) ≤
      5*inside G S v + 36 + (if Pure G k S v then (1:ℤ) else 0) := by
    have := hh v hv
    have := hf v hv
    have := h v hv
    unfold wt Pure
    split_ifs <;> omega
  have ht := sum_le_sum he
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_filter,← sum_filter,
    sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,sum_boole] at ht
  rw [← Nat.cast_sum,← Nat.cast_sum,← Nat.cast_sum] at ht
  unfold val phi price pay bill arcs at hb
  dsimp only [edgesBetween]
  replace ht : bill (wt 4) k S + ↑(edgesBetween G (S.filter (fun v => ¬Pure G k S v)) S) + 3*↑(edgesBetween G (S.filter (fun v => k v = 3)) S) ≤ 5*↑(arcs G S) + ↑S.card*36 + ↑(S.filter (Pure G k S)).card := by
    unfold bill arcs edgesBetween
    exact ht
  unfold bill arcs edgesBetween at ht
  omega

lemma IH.center (ih : IH G 4 n) (hs : S.card ≤ n) (hv : Valid G k S)
    (hb : 0 < val 4 G k S) : ∃ x, Center G k S x := by
  have hd : Range 4 := ⟨by decide,by decide⟩
  have h₁ := ih.labels hd hs hv hb
  have h₂ (v : V) (h : v ∈ S) := ih.nonfree hd hs hv hb h
  let X := S.filter (Pure G k S)
  let Y := S.filter (fun v => ¬Pure G k S v)
  let L := S.filter (fun v => k v = 3)
  let Z := X.filter (fun v => 0 < inside G L v)
  have hless : edgesBetween G Y S + 3 * edgesBetween G L S < X.card :=
    price_count hv h₁ h₂ hb
  have hX : X ⊆ S := filter_subset _ _
  have hZ : Z ⊆ X := filter_subset _ _
  have hZ' : Z.card ≤ edgesBetween G L S := by
    apply le_trans _ (to_arcs G (hZ.trans hX) L)
    have hh := sum_le_sum (s:=Z) (f:=fun _ => (1:ℕ)) (g:=inside G L)
      (fun _ hm => (mem_filter.mp hm).2)
    simpa only [sum_const,smul_eq_mul,mul_one,edgesBetween] using hh
  have he : edgesBetween G X Z ≤ 3 * Z.card := by
    apply (to_arcs G hX Z).trans
    have hh : edgesBetween G Z S = ∑ _v ∈ Z, 3 :=
      sum_congr rfl fun _ hm => (mem_filter.mp (hZ hm)).2.2
    rw [hh,sum_const,smul_eq_mul,Nat.mul_comm]
  have hY := to_arcs G hX Y
  have hall : ∃ x ∈ X, inside G Y x + inside G Z x = 0 := by
    by_contra! ht
    have hu := sum_le_sum (s:=X) (f:=fun _ => (1:ℕ)) (g:=fun v => inside G Y v + inside G Z v)
      (fun v hm => Nat.pos_of_ne_zero (ht v hm))
    rw [sum_const,smul_eq_mul,mul_one,sum_add_distrib] at hu
    change X.card ≤ edgesBetween G X Y + edgesBetween G X Z at hu
    omega
  obtain ⟨x,hx,heq⟩ := hall
  have ha : ∀ v ∈ hood G S x, Pure G k S v := by
    intro v h
    obtain ⟨hm,a⟩ := in_hood.mp h
    by_contra hn
    exact inside_zero (show inside G Y x = 0 by omega) (mem_filter.mpr ⟨hm,hn⟩) a
  refine ⟨x,hX hx,(mem_filter.mp hx).2,ha,?_⟩
  intro v hm hpos
  by_contra! hu
  have hv' : v ∈ L := mem_filter.mpr ⟨hm,by have := h₁ v hm;omega⟩
  obtain ⟨u,hu',a⟩ := inside_pos_iff.mp hpos
  obtain ⟨h₃,h₄⟩ := in_hood.mp hu'
  have hz : u ∈ Z := mem_filter.mpr
    ⟨mem_filter.mpr ⟨h₃,ha u hu'⟩,inside_pos_iff.mpr ⟨v,hv',a.symm⟩⟩
  exact inside_zero (show inside G Z x = 0 by omega) hz h₄

end Gap.Order.Mid
