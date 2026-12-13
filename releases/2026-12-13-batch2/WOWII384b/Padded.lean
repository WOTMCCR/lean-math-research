module
public import TwoDom
public import Cubic
@[expose] public section

/-!
Taking a square grid of sensors, giving the main clique lengths stride two,
then padding them by either u or u+1 fills the gaps between consecutive orders
of the same parity. The lower construction therefore works at every sufficiently
large order, not merely on a subsequence.
-/
noncomputable section
open Finset SimpleGraph
namespace TriangleSpectrum

abbrev Grid (r : ℕ) := Fin r × Fin r

def baseOrder (r : ℕ) := 6*r^3 + 9*r^2 + 1

def padded (r u : ℕ) (hr : 5 ≤ r) (hu : u ≤ 30) (S : Finset (Grid r)) : Layout where
  I := Grid r
  inhabited := ⟨⟨⟨0,by omega⟩,⟨0,by omega⟩⟩⟩
  a := fun x => r + 2 + 2*x.1.val + u + if x ∈ S then 1 else 0
  b := fun x => 2 + x.2.val
  bmin := by intro x; omega
  small := by intro x; split <;> omega
  fits := by
    intro x
    change r + 2 + 2*x.1.val + u + (if x ∈ S then 1 else 0) ≤ 4 * Fintype.card (Fin r × Fin r)
    rw [Fintype.card_prod,Fintype.card_fin]
    have h : 3*r+31 ≤ 4*(r*r) := by nlinarith
    split <;> omega
  unique := by
    intro i j ha hb
    apply Prod.ext
    · apply Fin.ext
      split_ifs at ha <;> omega
    · exact Fin.ext (Nat.add_left_cancel hb)

lemma sum_double (r : ℕ) : (∑ i : Fin r, 2*i.val) + r = r^2 := by
  have hrange (n : ℕ) : (∑ i ∈ range n, 2*i) + n = n^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      nlinarith
  have hf : (∑ i : Fin r, 2*i.val) = ∑ i ∈ range r, 2*i := by
    rw [sum_fin_eq_sum_range]
    apply sum_congr rfl
    intro i hi
    simp [mem_range.mp hi]
  rw [hf,hrange]

lemma grid_card (r : ℕ) : Fintype.card (Grid r) = r^2 := by
  unfold Grid
  rw [Fintype.card_prod,Fintype.card_fin,pow_two]

lemma mass_grid (r u : ℕ) (hr : 5 ≤ r) (hu : u ≤ 30) (S : Finset (Grid r)) :
    (padded r u hr hu S).M = r^2*(3*r+4) + r^2*u + S.card := by
  have hgrid₁ : (∑ x : Grid r, 2*x.1.val) + r^2 = r^3 := by
    unfold Grid
    rw [Fintype.sum_prod_type]
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    rw [← mul_sum]
    nlinarith [congrArg (fun y => r*y) (sum_double r)]
  have hgrid₂ : (∑ x : Grid r, 2*x.2.val) + r^2 = r^3 := by
    unfold Grid
    rw [Fintype.sum_prod_type]
    change (∑ _ : Fin r, ∑ j : Fin r, 2*j.val) + r^2 = _
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    nlinarith [congrArg (fun y => r*y) (sum_double r)]
  rw [Layout.mass_formula]
  have he : (∑ x : (padded r u hr hu S).I,
        ((padded r u hr hu S).a x + 2*(padded r u hr hu S).b x)) =
      ∑ x : Grid r, ((r+6+u) + 2*x.1.val + 2*x.2.val + if x ∈ S then 1 else 0) := by
    change (∑ x : Grid r, (r+2+2*x.1.val+u+(if x ∈ S then 1 else 0)+2*(2+x.2.val))) = _
    apply sum_congr rfl
    intro x _
    omega
  rw [he, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_univ,
    smul_eq_mul, grid_card, sum_boole]
  have hS : univ.filter (fun x => x ∈ S) = S := by ext; simp
  rw [hS,Nat.cast_id]
  nlinarith

lemma order_padded (r u : ℕ) (hr : 5 ≤ r) (hu : u ≤ 30) (S : Finset (Grid r)) :
    Fintype.card (padded r u hr hu S).V = baseOrder r + 2*(r^2*u + S.card) := by
  rw [Layout.order_formula, mass_grid]
  change Fintype.card (Grid r) + _ + 1 = _
  rw [grid_card,baseOrder]
  ring

lemma parity_bracket (n : ℕ) (hn : 1621 ≤ n) :
    ∃ r : ℕ, 5 ≤ r ∧ baseOrder r ≤ n ∧ n < baseOrder (r+2) ∧
      (n - baseOrder r) % 2 = 0 := by
  let P := fun r => baseOrder r ≤ n ∧ (n - baseOrder r) % 2 = 0
  have h₀ : ∃ k, 5 ≤ k ∧ k ≤ n ∧ P k := by
    by_cases h : n % 2 = 0
    · exact ⟨5,by omega,by omega,by change 976 ≤ n ∧ (n-976)%2=0; omega⟩
    · exact ⟨6,by omega,by omega,by change 1621 ≤ n ∧ (n-1621)%2=0; omega⟩
  obtain ⟨k,hk,hkn,hkP⟩ := h₀
  let r := Nat.findGreatest P n
  have hr : 5 ≤ r := hk.trans (Nat.le_findGreatest hkn hkP)
  have hspec : P r := Nat.findGreatest_spec hkn hkP
  refine ⟨r,hr,hspec.1,?_,hspec.2⟩
  by_contra! h
  have h₁ : r+2 ≤ n := by
    unfold baseOrder at h
    nlinarith
  have h₂ : baseOrder (r+2) = baseOrder r + 2*(18*r^2+54*r+42) := by
    unfold baseOrder
    ring
  have h₃ : (n-baseOrder (r+2))%2=0 := by
    have := hspec.2
    omega
  exact Nat.findGreatest_is_greatest (P := P) (n := n) (k := r+2)
    (show r < r+2 by omega) h₁ ⟨h,h₃⟩

lemma realize_order (n : ℕ) (hn : 1621 ≤ n) :
    ∃ L : Layout, Fintype.card L.V = n ∧ n^2 ≤ 625 * (Fintype.card L.I + 2)^3 := by
  obtain ⟨r,hr,hlo,hhi,hmod⟩ := parity_bracket n hn
  let d := (n - baseOrder r) / 2
  have he : n = baseOrder r + 2*d := by unfold d; omega
  have hr₂ : 0 < r^2 := by nlinarith
  let u := d / r^2
  have hu : u ≤ 30 := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hr₂).mpr
    unfold baseOrder at he hhi
    nlinarith
  have hc : d % r^2 ≤ (univ : Finset (Grid r)).card := by
    rw [card_univ,grid_card]
    exact (Nat.mod_lt _ hr₂).le
  obtain ⟨S,_,hS⟩ := le_card_iff_exists_subset_card.mp hc
  refine ⟨padded r u hr hu S,?_,?_⟩
  · rw [order_padded,hS,show r^2*u + d%r^2 = d from Nat.div_add_mod _ _]
    exact he.symm
  · change n^2 ≤ 625 * (Fintype.card (Grid r) + 2)^3
    rw [grid_card]
    have hb : n ≤ 25*r^3 := by
      unfold baseOrder at hhi
      nlinarith [Nat.mul_le_mul_right (r^2) hr, Nat.mul_le_mul_right r hr]
    calc
      n^2 ≤ (25*r^3)^2 := Nat.pow_le_pow_left hb _
      _ = 625*(r^2)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- A lower family at every sufficiently large integer order. -/
theorem triangle_distinct_lower (n : ℕ) (hn : 1621 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (_ : DecidableRel G.Adj), Fintype.card V = n ∧ G.Connected ∧
      Function.Injective G.numTrianglesAtVertex ∧ n^2 ≤ 625 * (G.kDominationNumber 2)^3 := by
  obtain ⟨L,h₁,h₂⟩ := realize_order n hn
  exact ⟨L.V,inferInstance,inferInstance,L.G,inferInstance,h₁,L.connected,
    L.triangle_distinct,by rw [L.γ_eq]; exact h₂⟩

end TriangleSpectrum
