module
public import OMidEnd

@[expose] public section
namespace Gap.Order
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable [Fintype V]

omit [DecidableEq V] in
lemma actual_valid (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    Valid G (fun v => G.degree v) S := by
  intro v _
  exact (inside_mono (G:=G) (subset_univ S) v).trans_eq (inside_full fun _ _ => mem_univ _)

lemma omit_max (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.kDominationNumber 2 + size G (fun v => G.degree v) S ≤ Fintype.card V := by
  obtain ⟨U,_,hf,he⟩ := optimal G (fun v => G.degree v) S
  rw [← he]
  apply omit_le G
  intro v hv
  have h := inside_split G (subset_univ U) v
  rw [inside_full (fun _ _ => mem_univ _)] at h
  have hh := hf v hv
  dsimp only at hh
  omega

omit [DecidableEq V] in
lemma some_pack (hG : G.Connected) (hn : 2 < Fintype.card V) :
    1 ≤ size G (fun v => G.degree v) univ := by
  obtain ⟨v,hv⟩ := high_vertex hG hn
  have hf : Fits G (fun v => G.degree v) {v} := by
    intro x hx
    rw [mem_singleton.mp hx,inside_self]
    exact hv
  simpa using hf.le_size (subset_univ _)

lemma twos (hG : G.Connected) (ht : ∀ x ∈ T, G.degree x = 2) (hu : ∃ x, x ∉ T) :
    T.card ≤ 2 * size G (fun v => G.degree v) T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h0 : T = ∅
    · simp [h0]
    obtain ⟨x,hx,y,hy,a⟩ := crossing hG (nonempty_iff_ne_empty.mpr h0) hu
    let A := insert x (hood G T x)
    have ha : A ⊆ T := insert_subset hx (hood_sub _ _ _)
    have hle : A.card ≤ 2 := by
      have h₁ := inside_split G (subset_univ T) x
      rw [inside_full (fun _ _ => mem_univ _),ht x hx] at h₁
      have h₂ : 0 < inside G (univ \ T) x :=
        inside_pos_iff.mpr ⟨y,mem_sdiff.mpr ⟨mem_univ _,hy⟩,a⟩
      rw [show A = insert x (hood G T x) from rfl,card_insert_of_notMem (self_not_hood _ _ _),hood_card]
      omega
    have hx' : x ∉ T \ A := fun hx' => (mem_sdiff.mp hx').2 (mem_insert_self _ _)
    have hss : T \ A ⊂ T := ⟨sdiff_subset,fun hh => hx' (hh hx)⟩
    have hprev := ih _ hss (fun z hz => ht z (mem_sdiff.mp hz).1) ⟨x,hx'⟩
    obtain ⟨U,hs,hf,he⟩ := optimal G (fun v => G.degree v) (T \ A)
    have hsub : ({x}:Finset V) ⊆ T := singleton_subset_iff.mpr hx
    have hh : Fits G (fun v => G.degree v) {x} := by
      intro v hv
      rw [mem_singleton.mp hv,inside_self]
      exact le_of_eq (ht x hx).symm
    have h₃ : Disjoint ({x}:Finset V) U := disjoint_singleton_left.mpr (fun h => hx' (hs h))
    have h₄ : ∀ u ∈ ({x}:Finset V), ∀ v ∈ U, ¬ G.Adj u v := by
      intro u hu v hv
      rw [mem_singleton.mp hu]; exact inside_zero (hood_closed G T x) (hs hv)
    have hbt := union_free hsub (hs.trans sdiff_subset) h₃ hh hf h₄
    rw [card_singleton,he] at hbt
    rw [card_sdiff_of_subset ha] at hprev
    omega

def unit (d u : ℕ) : ℤ := 9*(u:ℤ) - 18*((u-d:ℕ):ℤ) - d

lemma high_d (hG : G.Connected) (hn : 2 < Fintype.card V) {d : ℕ}
    (hd : 9 ≤ d) (hi : ∃ v, 3 ≤ G.degree v) :
    bill (unit d) (fun v => G.degree v) univ ≤ 18*(d:ℤ)*size G (fun v => G.degree v) univ + (18-2*(d:ℤ)) := by
  let H := univ.filter (fun v => 3 ≤ G.degree v)
  let T := univ.filter (fun v => G.degree v = 2)
  have hH := half (actual_valid G H) (fun v hv => (mem_filter.mp hv).2)
  have hT : T.card ≤ 2 * size G (fun v => G.degree v) T := by
    obtain ⟨v,hv⟩ := hi
    apply twos hG (fun _ hx => (mem_filter.mp hx).2)
    exact ⟨v,fun h => by have := (mem_filter.mp h).2;omega⟩
  have hh := hH.trans (Nat.mul_le_mul_left 2 (size_mono G (fun v => G.degree v) (subset_univ H)))
  have ht := hT.trans (Nat.mul_le_mul_left 2 (size_mono G (fun v => G.degree v) (subset_univ T)))
  have point (v : V) (_ : v ∈ univ) : unit d (G.degree v) ≤
      (if 3 ≤ G.degree v then 8*(d:ℤ) else 0) + (if G.degree v = 2 then (9:ℤ) else 0) := by
    unfold unit;split_ifs <;> omega
  have hb := sum_le_sum point
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hb
  change bill (unit d) (fun v => G.degree v) univ ≤ (H.card:ℤ)*(8*d) + (T.card:ℤ)*9 at hb
  have hm := mul_le_mul_of_nonneg_left
    (show (H.card:ℤ) ≤ 2*size G (fun v => G.degree v) univ by exact_mod_cast hh)
    (show 0 ≤ 8*(d:ℤ) by omega)
  have hq := some_pack hG hn
  have hx := mul_nonneg (show 0 ≤ 2*(d:ℤ)-18 by omega)
    (show 0 ≤ (size G (fun v => G.degree v) univ:ℤ)-1 by omega)
  have ht' : (T.card:ℤ) ≤ 2*size G (fun v => G.degree v) univ := by exact_mod_cast ht
  linarith only [hm,hx,ht',hb]

end Gap.Order
