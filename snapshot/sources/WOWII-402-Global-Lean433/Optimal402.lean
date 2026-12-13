import Packing402

/-! Exact extremum for every sufficiently large order, with the full right
hand side of Written on the Wall II, Conjecture 402, and minimum degree ≥2. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2500000
namespace Fine402
open Finset SimpleGraph Upper402
variable {n : ℕ}

instance (n : ℕ) : Decidable (fits n) := by unfold fits;infer_instance

/-- Maximum value of γ₂ − 2(|I| + |X| + γₜ), for n ≥ 50000 and δ ≥ 2. -/
def answer (n : ℕ) := if fits n then (2*n-q n-3)/4 else (2*n-q n-4)/4

theorem strength (hn : 50000 ≤ n) : q n + 4 ≤ 2*n := by
  have h : 1000 ≤ q n := Nat.le_sqrt.mpr (by omega)
  have sq : q n ^ 2 ≤ 20*n := Nat.sqrt_le' _
  nlinarith [Nat.mul_le_mul_left (q n) h]

theorem bound {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hn : 50000 ≤ Fintype.card α) (hc : G.Connected) (δ : 2 ≤ G.minDegree) :
    G.kDominationNumber 2 ≤ rhs G + answer (Fintype.card α) := by
  have up : 4*G.kDominationNumber 2 + q (Fintype.card α) + 3 ≤
      2*Fintype.card α + 4*rhs G := Fine402.upper G hc hn δ
  unfold answer
  split
  · omega
  · rename_i h
    have ne : 2*Fintype.card α + 4*rhs G ≠ 4*G.kDominationNumber 2 + q (Fintype.card α) + 3 :=
      fun e => h (necessary G hc hn δ e)
    omega

/-- A graph witnesses the exact ordered value, with the original right-hand side. -/
def Realises (n d : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (G : SimpleGraph α) (_ : DecidableRel G.Adj),
    Fintype.card α = n ∧ G.Connected ∧ G.minDegree = 2 ∧ (I G).card = 0 ∧ (X G).card = 0 ∧
    G.kDominationNumber 2 = rhs G + d

theorem attain_basic (hn : 50000 ≤ n) (h : ¬ (fits n ∧ (q n+3)%4=2*n%4)) :
    Realises n (answer n) := by
  obtain ⟨r,k,l,f,g,i,he,hc,hδ,hI,hX,c⟩ := Booster402.near (n:=n) (by omega)
  let G := Booster402.graph f g i
  refine ⟨_,inferInstance,inferInstance,G,inferInstance,he,hc,hδ,hI,hX,?_⟩
  have b := bound G (by omega) hc hδ.ge
  rw [he] at b
  change 2*n + 4*rhs G ≤ 4*G.kDominationNumber 2 + q n + 7 at c
  have e := strength hn
  unfold answer at b ⊢
  split <;> rename_i hf
  · rw [if_pos hf] at b
    have hm : (q n+3)%4≠2*n%4 := fun x => h ⟨hf,x⟩
    omega
  · rw [if_neg hf] at b
    omega

open Triad402 in
theorem attain_tight (hn : 50000 ≤ n) (fit : fits n) (he : (q n+3)%4=2*n%4) :
    Realises n (answer n) := by
  obtain ⟨r,k,l,hr,hk,hl,cap,cnt,hq⟩ := Triad402.tune hn he fit
  obtain ⟨f,g,hg,room⟩ := Triad402.pack hr hk hl cap
  let j := mark (n:=k) (by omega)
  let v := mark (n:=r) (by omega)
  have hj : Function.Injective j := mark_inj _
  have hv : Function.Injective v := mark_inj _
  let J := Triad402.G f g j v
  have size : Fintype.card (Triad402.V r k l) = n := (Triad402.order _ _ _).trans cnt.symm
  have hc : J.Connected := Triad402.connected f g j v hr hv
  have hδ : J.minDegree = 2 := Triad402.minimum f g j v hr hj hv hg
  have hI : (I J).card=0 := Triad402.low f g j v hr hj hv hg
  have hX : (X J).card=0 := Triad402.exceptional f g j v hr hj hv room
  have hlo : r+k+l+3 ≤ J.kDominationNumber 2 := Triad402.lower f g j v hr (by omega) hj hg
  have ht : J.totalDominationNumber ≤ r+1 := Nat.sInf_le ⟨_,Triad402.total f g j v hr hv⟩
  have hrhs : rhs J ≤ 2*(r+1) := by unfold rhs;omega
  have up := bound J (by omega) hc hδ.ge
  rw [size] at up
  refine ⟨_,inferInstance,inferInstance,J,inferInstance,size,hc,hδ,hI,hX,?_⟩
  have a : answer n = (2*n-q n-3)/4 := if_pos fit
  omega

theorem attained (hn : 50000 ≤ n) : Realises n (answer n) := by
  by_cases h : fits n ∧ (q n+3)%4=2*n%4
  · exact attain_tight hn h.1 h.2
  · exact attain_basic hn h

theorem exact_maximum (hn : 50000 ≤ n) :
    Realises n (answer n) ∧
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      Fintype.card α = n → G.Connected → 2 ≤ G.minDegree →
      G.kDominationNumber 2 ≤ rhs G + answer n := by
  refine ⟨attained hn,?_⟩
  intro α _ _ G _ he h δ
  rw [←he]
  exact bound G (by omega) h δ

#print axioms bound
#print axioms attain_basic
#print axioms attain_tight
#print axioms attained
#print axioms Fine402.exact_maximum
end Fine402
