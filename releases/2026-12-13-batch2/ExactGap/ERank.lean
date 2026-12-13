module
public import EClass

@[expose] public section
namespace Gap.Order
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {J L : Finset V} {n : ℕ}

variable [Fintype V]

omit [DecidableEq V] in
lemma sharp_critical (G : SimpleGraph V) [DecidableRel G.Adj] :
    18*(G.edgeFinset.card:ℤ) - 15*excess G 3 univ - 3*(Fintype.card V:ℤ) -
      54*size G (fun v => G.degree v) univ ≤
        3*Three.val G (fun v => G.degree v) univ := by
  have hu (v : V) (_ : v ∈ univ) :
      unit 3 (G.degree v) + 3*((G.degree v - 3:ℕ):ℤ) ≤
        3 * Three.wt (G.degree v) - 6 * (inside G univ v:ℤ) := by
    rw [inside_full (fun _ _ => mem_univ _)]
    unfold unit Three.wt
    split_ifs <;> omega
  have hh := sum_le_sum hu
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,← Nat.cast_sum,
    ← Nat.cast_sum] at hh
  have ha := account G 3
  unfold bill excess at ha
  unfold Three.val phi arcs bill excess
  dsimp only at ha ⊢
  omega

lemma rank_obstruction (hG : G.Connected) {r : ℕ}
    (hn : Fintype.card V = 18*r+4)
    (hm : G.edgeFinset.card+1 = Fintype.card V+3*r)
    (hg : G.annihilationNumber+1+r ≤ G.kDominationNumber 2)
    (hl : ∀ x ∈ S, G.degree x ≤ 3) (hh : ∀ x ∉ S, 3 ≤ G.degree x)
    (hk : S.card = G.annihilationNumber + 1) : False := by
  let d := 3
  have hs : G.edgeFinset.card < ∑ v ∈ S, G.degree v := by
    by_contra! he
    have := annihilation_of_subset G he
    omega
  have hp (v : V) (_ : v ∈ univ) :
      (G.degree v - d) + d + (if v ∈ S then G.degree v else 0) =
        G.degree v + (if v ∈ S then d else 0) := by
    by_cases hx : v ∈ S
    · rw [ite_eq_left hx,ite_eq_left hx]
      have := hl v hx
      omega
    · rw [ite_eq_right hx,ite_eq_right hx]
      have := hh v hx
      omega
  have heq := sum_congr rfl hp
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    filter_mem_eq_inter,univ_inter,sum_const,sum_const,card_univ,smul_eq_mul,smul_eq_mul,
    hk,G.sum_degrees_eq_twice_card_edges] at heq
  have hc := cap_bound (d:=3) hG (by decide)
  dsimp only [d] at heq
  change excess G 3 univ + _ + _ = _ at heq
  have he : 2 ≤ excess G 3 univ := by omega
  have hu := omit_max G univ
  have hp := sharp_critical G
  have hr' := Three.rigid (Tight.of_connected hG) (actual_valid G univ) (by omega)
  obtain ⟨P,_,hp⟩ := Three.full_count hr' hG (by omega)
  omega

theorem second_step (hG : G.Connected) {r : ℕ} (hr : 1 ≤ r)
    (hn : Fintype.card V = 18*r+4)
    (hg : G.annihilationNumber+1+r ≤ G.kDominationNumber 2) :
    Fintype.card V+3*r ≤ G.edgeFinset.card := by
  have hu := Gap.upper hG (by omega)
  by_contra! bad
  have hm : G.edgeFinset.card+1 = Fintype.card V+3*r := by omega
  have hsize := omit_max G univ
  obtain ⟨S,hk,hs⟩ := least_degrees G
    (show G.annihilationNumber + 1 ≤ Fintype.card V by omega)
  obtain ⟨x,hx,hmax⟩ := exists_max_image S (fun v => G.degree v) (card_pos.mp (by omega))
  by_cases hd : G.degree x ≤ 2
  · have := low hG (by omega) hs (fun y hy => (hmax y hy).trans hd) hk
    omega
  have hd' : 3 ≤ G.degree x := by omega
  have h₁ := high hG hd' hmax (fun v hv => hs x hx v hv) hk
  have h₂ := Nat.mul_le_mul_left (G.degree x) hg
  rw [Nat.mul_add] at h₂
  have hx' : G.degree x = 3 := le_antisymm (by
    exact Nat.le_of_mul_le_mul_right (by omega) hr) hd'
  have hmin : ∀ v ∉ S, G.degree x ≤ G.degree v := fun v hv => hs x hx v hv
  rw [hx'] at hmin hmax
  exact rank_obstruction hG hn hm hg hmax hmin hk

end Gap.Order
