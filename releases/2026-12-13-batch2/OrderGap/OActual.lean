module
public import OWide

@[expose] public section
namespace Gap.Order
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable [Fintype V]

lemma critical (hG : G.Connected) :
    bill (unit 3) (fun v => G.degree v) univ ≤ 54 * (size G (fun v => G.degree v) univ:ℤ) + 12 := by
  have hb := Three.bound (Tight.of_connected hG) (actual_valid G univ)
  have hu (v : V) (_ : v ∈ univ) :
      unit 3 (G.degree v) ≤ 3 * Three.wt (G.degree v) - 6 * (inside G univ v:ℤ) := by
    rw [inside_full (fun _ _ => mem_univ _)]
    unfold unit Three.wt
    split_ifs <;> omega
  have hh := sum_le_sum hu
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← Nat.cast_sum] at hh
  unfold bill
  unfold Three.val phi arcs bill at hb
  dsimp only at hb ⊢
  omega

lemma mid_edge (hG : G.Connected) (hn : 2 < Fintype.card V)
    (hR : R = univ.filter (fun x => 2 ≤ G.degree x)) {d : ℕ} (hd : Mid.Range d) :
    bill (unit d) (fun v => G.degree v) univ =
      bill (Mid.wt d) (fun v => G.degree v) R - Mid.price d * arcs G R := by
  let L := univ \ R
  have h₁ (v : V) (hv : v ∈ R) : 2 ≤ G.degree v := by
    rw [hR] at hv; exact (mem_filter.mp hv).2
  have h₂ (v : V) (hv : v ∈ L) : G.degree v = 1 := by
    have hh := positive hG (by omega) v
    have hx := (mem_sdiff.mp hv).2
    rw [hR] at hx; simp only [mem_filter,mem_univ,true_and] at hx;omega
  have he (v : V) (hv : v ∈ L) : inside G R v = 1 := by
    refine (inside_full ?_).trans (h₂ v hv)
    intro y a
    rw [hR];exact mem_filter.mpr ⟨mem_univ _,no_double_leaf hG hn a (h₂ v hv)⟩
  have hu (v : V) (hv : v ∈ R) :
      unit d (G.degree v) = Mid.wt d (G.degree v) - Mid.price d * inside G univ v := by
    rw [inside_full (fun _ _ => mem_univ _)]
    have hm := h₁ v hv
    unfold unit Mid.wt Mid.price
    split
    · omega
    split
    · have hz : G.degree v - d = 0 := by omega
      rw [hz];push_cast;ring
    · rw [Nat.cast_sub (by omega)];ring
  have hℓ (v : V) (hv : v ∈ L) :
      unit d (G.degree v) = Mid.price d * inside G R v := by
    rw [he v hv,h₂ v hv]
    have hz := hd.lo
    unfold unit Mid.price
    rw [show 1-d = 0 by omega];push_cast;ring
  have ha := sum_congr rfl hu
  have hb := sum_congr rfl hℓ
  rw [sum_sub_distrib,← mul_sum,← Nat.cast_sum] at ha
  rw [← mul_sum,← Nat.cast_sum] at hb
  change bill (unit d) (fun v => G.degree v) R =
    bill (Mid.wt d) (fun v => G.degree v) R - Mid.price d * edgesBetween G R univ at ha
  change bill (unit d) (fun v => G.degree v) L = Mid.price d * edgesBetween G L R at hb
  rw [bill_split _ _ (subset_univ R),ha,hb,edges_split _ (subset_univ R),
    edges_comm G L R]
  unfold L
  push_cast
  ring

lemma middle (hG : G.Connected) (hn : 2 < Fintype.card V) {d : ℕ} (hd : Mid.Range d) :
    bill (unit d) (fun v => G.degree v) univ ≤ 18*(d:ℤ)*size G (fun v => G.degree v) univ := by
  let R := univ.filter (fun v => 2 ≤ G.degree v)
  have hh := Mid.bound hd (actual_valid G R)
  rw [mid_edge hG hn (R:=R) rfl hd]
  have he := size_mono G (fun v => G.degree v) (subset_univ R)
  unfold Mid.val phi at hh
  exact (sub_nonpos.mp hh).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast he) hd.pay_pos.le)

theorem local_target (hG : G.Connected) (hn : 2 < Fintype.card V) {d : ℕ} (hd : 3 ≤ d)
    (hi : ∃ v, 3 ≤ G.degree v) :
    bill (unit d) (fun v => G.degree v) univ ≤ 18*(d:ℤ)*size G (fun v => G.degree v) univ + (18-2*(d:ℤ)) := by
  by_cases h : 9 ≤ d
  · exact high_d hG hn h hi
  by_cases h₀ : d = 3
  · subst d;have := critical hG;omega
  have hh := middle hG hn (d:=d) ⟨by omega,by omega⟩
  omega

end Gap.Order
