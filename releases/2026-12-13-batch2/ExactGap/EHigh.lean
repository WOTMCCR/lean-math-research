module
public import ERigid
public import OProfile

@[expose] public section
namespace Gap.Order
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {J L : Finset V} {n : ℕ}

lemma third (hv : Valid G k S) (hk : ∀ v ∈ S, 2 ≤ k v) :
    S.card ≤ 3 * size G k S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : ∀ v ∈ S, 3 ≤ k v
    · have := half hv h
      omega
    push Not at h
    obtain ⟨x,hx,hk'⟩ := h
    let A := insert x (hood G S x)
    have ha : A ⊆ S := insert_subset hx (hood_sub _ _ _)
    have hle : A.card ≤ 3 := by
      rw [show A = insert x (hood G S x) from rfl,
        card_insert_of_notMem (self_not_hood _ _ _),hood_card]
      have := hv x hx
      omega
    have hx' : x ∉ S \ A := fun hx' => (mem_sdiff.mp hx').2 (mem_insert_self _ _)
    have hss : S \ A ⊂ S := ⟨sdiff_subset,fun hh => hx' (hh hx)⟩
    have hprev := ih _ hss (hv.mono sdiff_subset) (fun z hz => hk z (mem_sdiff.mp hz).1)
    have hsub : ({x}:Finset V) ⊆ A := singleton_subset_iff.mpr (mem_insert_self _ _)
    have hh : Fits G k {x} := by
      intro v hv'
      rw [mem_singleton.mp hv',inside_self]
      exact hk x hx
    have hbt := Three.drop_free hsub ha hh (by rw [edges_single]; exact hood_closed G S x)
    rw [card_singleton] at hbt
    rw [card_sdiff_of_subset ha] at hprev
    omega

omit [DecidableEq V] in
lemma two_high (ha : A ⊆ S) (hk : ∀ v ∈ A, 3 ≤ k v) (hh : 2 ≤ A.card) :
    2 ≤ size G k S := by
  obtain ⟨U,hU,hc⟩ := exists_subset_card_eq hh
  have hf : Fits G k U := by
    intro v hv
    have hm : inside G U v < U.card :=
      card_lt_card ((ssubset_iff_of_subset (hood_sub G U v)).mpr ⟨v,hv,self_not_hood G U v⟩)
    have := hk v (hU hv)
    omega
  exact hc ▸ hf.le_size (hU.trans ha)

variable [Fintype V]

lemma sharp_wide (hG : G.Connected) (hn : 2 < Fintype.card V) {d : ℕ}
    (hd : 9 ≤ d) :
    bill (unit d) (fun v => G.degree v) univ ≤
      18*(d:ℤ)*size G (fun v => G.degree v) univ + (17-3*(d:ℤ)) := by
  let H := univ.filter (fun v => 3 ≤ G.degree v)
  let T := univ.filter (fun v => G.degree v = 2)
  let q := size G (fun v => G.degree v) univ
  have hall : ∀ v ∈ H, 3 ≤ G.degree v := fun _ hv => (mem_filter.mp hv).2
  have hH := half (actual_valid G H) hall
  have hh := hH.trans (Nat.mul_le_mul_left 2 (size_mono G (fun v => G.degree v) (subset_univ H)))
  have ht : H.card + T.card ≤ 3*q := by
    have hdis : Disjoint H T := disjoint_left.mpr fun v hv hv' => by
      have := hall v hv
      have := (mem_filter.mp hv').2
      omega
    rw [← card_union_of_disjoint hdis]
    apply (third (actual_valid G (H ∪ T)) ?_).trans
      (Nat.mul_le_mul_left 3 (size_mono G (fun v => G.degree v) (subset_univ _)))
    intro v hv
    rcases mem_union.mp hv with hv|hv
    · have := hall v hv;omega
    · exact (mem_filter.mp hv).2.ge
  have point (v : V) (_ : v ∈ univ) : unit d (G.degree v) ≤
      (if 3 ≤ G.degree v then 8*(d:ℤ) else 0) + (if G.degree v = 2 then (9:ℤ) else 0) := by
    unfold unit;split_ifs <;> omega
  have hb := sum_le_sum point
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hb
  change bill (unit d) (fun v => G.degree v) univ ≤ (H.card:ℤ)*(8*d) + (T.card:ℤ)*9 at hb
  change _ ≤ 18*(d:ℤ)*q + (17-3*(d:ℤ))
  have ht' : (H.card:ℤ)+T.card ≤ 3*q := by exact_mod_cast ht
  by_cases hq : 2 ≤ q
  · have hm := mul_le_mul_of_nonneg_left
      (show (H.card:ℤ) ≤ 2*q by exact_mod_cast hh)
      (show 0 ≤ 8*(d:ℤ)-9 by omega)
    have hx := mul_nonneg (show 0 ≤ 2*(d:ℤ)-9 by omega)
      (show 0 ≤ (q:ℤ)-2 by omega)
    linarith only [hm,hx,ht',hb,show 9 ≤ (d:ℤ) by omega]
  · have hq₁ : 1 ≤ q := some_pack hG hn
    have hq₂ : (q:ℤ) = 1 := by omega
    have hx : H.card ≤ 1 := by
      by_contra! h
      exact hq (two_high (subset_univ H) hall h)
    have hm := mul_le_mul_of_nonneg_left
      (show (H.card:ℤ) ≤ 1 by omega) (show 0 ≤ 8*(d:ℤ)-9 by omega)
    rw [hq₂] at ht' ⊢
    linarith only [hm,ht',hb,show 9 ≤ (d:ℤ) by omega]

end Gap.Order
