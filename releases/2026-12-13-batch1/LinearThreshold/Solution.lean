module
public import WestAll

@[expose] public section
namespace LinearTransversals
open Finset

/-- For each sufficiently large scaling parameter, a linear 33-uniform,
16-regular, resolvable hypergraph whose every transversal beats 1/34
of vertices plus edges, quantitatively. -/
theorem resolvable_33 (N : ℕ) (hN : 67108864 ≤ N) :
    ∃ F : Finset (Finset (Fin (170*N) × Fin 33)),
      F.card = 2720*N ∧
      (∀ E ∈ F, E.card = 33) ∧
      (∀ E ∈ F, ∀ H ∈ F, E ≠ H → (E ∩ H).card ≤ 1) ∧
      (∀ x, (F.filter (fun E => x ∈ E)).card = 16) ∧
      (∃ R : Fin 16 × Fin (170*N) → Finset (Fin (170*N) × Fin 33),
        Function.Injective R ∧ F = univ.image R ∧ ∀ c x, ∃! i, x ∈ R (c,i)) ∧
      ∀ D : Finset (Fin (170*N) × Fin 33), (∀ E ∈ F, ∃ x ∈ D, x ∈ E) →
        246*N < D.card ∧
        Fintype.card (Fin (170*N) × Fin 33) + F.card < 34 * D.card ∧
        123 * (Fintype.card (Fin (170*N) × Fin 33) + F.card) < 4165 * D.card := by
  obtain ⟨P,hP,hcl,hsv⟩ := West.bound33 (I := Fin (170*N)) (J := Fin 33)
    N hN (Fintype.card_fin _) (Fintype.card_fin _)
  obtain ⟨F,hF,hk,hlin,hd,hR,hτ⟩ :=
    West.realize P hP hcl (by simp) (by simp only [Fintype.card_prod,Fintype.card_fin]; omega) (t := 246*N) hsv
  simp only [Fintype.card_fin] at hk hF
  refine ⟨F,by omega,hk,hlin,hd,hR,?_⟩
  intro D hD
  have := hτ D hD
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
  omega

/-- A finite sufficient criterion for resolvable, linear and regular
uniform hypergraphs without a transversal of size at most t.
The monomial weights are arbitrary natural numbers. -/
theorem finite_criterion (M k d t K a b : ℕ)
    (hk : 1 < k) (ht : t ≤ M*k) (hs : 2*k*((d+1)*k) ≤ K) (hn : K < M*k)
    (h : (2*(1+(M*k)*(M*k))^K * ((a+b)^k-b^k)^M)^(d+1) <
      ((M*k).choose t)^d * (a^t*b^(M*k-t))^(d+1)) :
    ∃ F : Finset (Finset (Fin M × Fin k)),
      F.card = (d+1)*M ∧
      (∀ E ∈ F, E.card = k) ∧
      (∀ E ∈ F, ∀ H ∈ F, E ≠ H → (E ∩ H).card ≤ 1) ∧
      (∀ x, (F.filter (fun E => x ∈ E)).card = d+1) ∧
      (∃ R : Fin (d+1) × Fin M → Finset (Fin M × Fin k),
        Function.Injective R ∧ F = univ.image R ∧ ∀ c x, ∃! i, x ∈ R (c,i)) ∧
      ∀ D : Finset (Fin M × Fin k), (∀ E ∈ F, ∃ x ∈ D, x ∈ E) → t < D.card := by
  have hk₀ : 0 < K := lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (Nat.mul_pos (Nat.succ_pos d) (by omega))) hs
  obtain ⟨P,hP,hcl,hsv⟩ := West.weighted_select (I := Fin M) (J := Fin k)
    (t := t) (a := a) (b := b) (d := d) hk₀ (by simpa using hs)
    (by simpa [Fintype.card_prod] using hn) (by simpa using hk)
    (by simpa [West.loss,Fintype.card_prod] using h)
  simpa only [Fintype.card_fin] using West.realize P hP hcl
    (by simpa using hk) (by simpa [Fintype.card_prod] using ht) hsv

/-- Linear uniform counterexamples at every uniformity from 33 on.
For every lower bound on the number of blocks per parallel class,
the degree is specified and the same relative margin is attained. -/
theorem every_k_from_33 (k L : ℕ) (hk : 33 ≤ k) :
    let r := min (k/2) ((k+26)/3)
    ∃ M : ℕ, L < M ∧ ∃ F : Finset (Finset (Fin M × Fin k)),
      F.card = r*M ∧
      (∀ E ∈ F, E.card = k) ∧
      (∀ E ∈ F, ∀ H ∈ F, E ≠ H → (E ∩ H).card ≤ 1) ∧
      (∀ x, (F.filter (fun E => x ∈ E)).card = r) ∧
      (∃ R : Fin r × Fin M → Finset (Fin M × Fin k),
        Function.Injective R ∧ F = univ.image R ∧ ∀ c x, ∃! i, x ∈ R (c,i)) ∧
      ∀ D : Finset (Fin M × Fin k), (∀ E ∈ F, ∃ x ∈ D, x ∈ E) →
        Fintype.card (Fin M × Fin k) + F.card < (k+1)*D.card ∧
        246*(Fintype.card (Fin M × Fin k) + F.card) < 245*(k+1)*D.card := by
  exact West.all_uniformities k L hk

end LinearTransversals
