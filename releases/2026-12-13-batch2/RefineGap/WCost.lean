module
public import WSix

@[expose] public section
namespace WG.Six
open Finset SimpleGraph


open HG

lemma six_sum (f : Fin 6 → ℕ) :
    ∑ u, f u = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
  rw [show (univ : Finset (Fin 6)) = {0,1,2,3,4,5} from by decide]
  iterate 5 rw [sum_insert (by decide)]
  rw [sum_singleton]

def price (b : Bool) : ℕ := if b then 4 else 3

lemma exact_price : ∀ b, ∑ u, (if pick b u then 1 else 0) = price b := by
  intro b
  rw [six_sum]
  cases b <;> decide

lemma low_price (b : Bool) (f : Fin 6 → ℕ) (h : ∀ u, 1 ≤ f u + f (act b u)) :
    price b ≤ ∑ u, f u := by
  rw [six_sum]
  cases b
  · have h₀ : 1 ≤ f 0 + f 1 := h 0
    have h₂ : 1 ≤ f 2 + f 3 := h 2
    have h₄ : 1 ≤ f 4 + f 5 := h 4
    change 3 ≤ _
    omega
  · have h₀ : 1 ≤ f 0 + f 1 := h 0
    have h₁ : 1 ≤ f 1 + f 2 := h 1
    have h₂ : 1 ≤ f 2 + f 0 := h 2
    have h₃ : 1 ≤ f 3 + f 4 := h 3
    have h₄ : 1 ≤ f 4 + f 5 := h 4
    have h₅ : 1 ≤ f 5 + f 3 := h 5
    change 4 ≤ _
    omega

variable {i j : ℕ}

lemma price_sum (i j : ℕ) : ∑ x : Block i j, price (mode x) = 4*i+3*j := by
  rw [Fintype.sum_sum_type]
  simp [mode,price,Nat.mul_comm]

variable (e : Cell6 i j ≃ Fin ((i+j)*6))

lemma count (S : Finset (Fin ((i+j)*6))) :
    S.card = ∑ x : Block i j, ∑ u : Fin 6, if e (x,u) ∈ S then 1 else 0 := by
  rw [← Fintype.sum_prod_type (fun z : Cell6 i j => if e z ∈ S then 1 else 0),
      Equiv.sum_comp e (fun z => if z ∈ S then 1 else 0)]
  simp

lemma criterion (S : Finset (Fin ((i+j)*6))) :
    hits (block e) S ↔ ∀ x u, e (x,u) ∈ S ∨ e (x,act (mode x) u) ∈ S := by
  constructor
  · intro h x u
    obtain ⟨v,hv,hs⟩ := h (e (x,u))
    simp [block,nxt] at hv
    rcases hv with rfl | rfl <;> simp [hs]
  · intro h w
    obtain ⟨⟨x,u⟩,rfl⟩ := e.surjective w
    rcases h x u with h₁|h₂
    · exact ⟨_,by simp [block],h₁⟩
    · exact ⟨_,by simp [block,nxt],h₂⟩

lemma value : tau (block e) = 4*i+3*j := by
  let S := univ.filter fun z => pick (mode (e.symm z).1) (e.symm z).2 = true
  have hs : hits (block e) S := by
    rw [criterion]
    intro x u
    simpa [S] using cover (mode x) u
  have hu := lower_tau hs
  obtain ⟨T,ht,he⟩ := optimum (block e)
  have hl : ∑ x : Block i j, price (mode x) ≤ T.card := by
    rw [count e]
    apply sum_le_sum
    intro x _
    apply low_price
    intro u
    rcases (criterion e T).mp ht x u with h|h
    · simp [h]
    · simp [h]
  have ha : S.card = ∑ x : Block i j, price (mode x) := by
    rw [count e]
    apply sum_congr rfl
    intro x _
    simpa [S] using exact_price (mode x)
  rw [ha,price_sum] at hu
  rw [price_sum,he] at hl
  exact Nat.le_antisymm hu hl

end WG.Six
