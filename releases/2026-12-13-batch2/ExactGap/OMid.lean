module
public import OThreeEnd

@[expose] public section
namespace Gap.Order.Mid
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

def wt (d u : ℕ) : ℤ :=
  if u ≤ 1 then 0
  else if u ≤ d then (18 - (d:ℤ)) * u - d else (d:ℤ) * (17 - u)

def top (d : ℕ) : ℤ := (d:ℤ) * (17 - d)

def price (d : ℕ) : ℤ := 9 - (d:ℤ)

def pay (d : ℕ) : ℤ := 18 * (d:ℤ)

def rate (d : ℕ) : ℤ := 18 - (d:ℤ)

noncomputable abbrev val (d : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (S : Finset V) : ℤ :=
  phi G k (wt d) (price d) (pay d) S

def IH (G : SimpleGraph V) [DecidableRel G.Adj] (d n : ℕ) : Prop :=
  ∀ (T : Finset V) (j : V → ℕ), T.card < n → Valid G j T → val d G j T ≤ 0

variable {d n : ℕ}

structure Range (d : ℕ) : Prop where
  lo : 4 ≤ d
  hi : d ≤ 8

lemma Range.cases (hd : Range d) : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 := by
  obtain ⟨lo,hi⟩ := hd;omega

lemma Range.pay_pos (hd : Range d) : 0 < pay d := by
  unfold pay
  have := hd.lo
  omega

lemma Range.price_pos (hd : Range d) : 0 < price d := by
  unfold price
  have := hd.hi
  omega

lemma Range.rate_pos (hd : Range d) : 0 < rate d := by
  unfold rate
  have := hd.hi
  omega

lemma max_wt (hd : Range d) (r : ℕ) : wt d r ≤ top d := by
  rcases hd.cases with rfl|rfl|rfl|rfl|rfl <;> unfold wt top <;> split_ifs <;> omega

lemma low_wt (d r : ℕ) (hr : r ≤ 1) : wt d r = 0 := by rw [wt,ite_eq_left hr]

lemma wt_two (hd : Range d) : wt d 2 = 36 - 3*(d:ℤ) := by
  unfold wt;have := hd.lo;split_ifs <;> omega

set_option maxHeartbeats 600000 in
lemma loss (hd : Range d) (r i : ℕ) :
    wt d r - wt d (r-i) ≤ rate d * i + if r=i+1 then 2*price d else 0 := by
  rcases hd.cases with rfl|rfl|rfl|rfl|rfl <;> unfold wt rate price <;> split_ifs <;> omega

lemma loss_crude (hd : Range d) (r i : ℕ) :
    wt d r - wt d (r-i) ≤ (36 - 3*(d:ℤ)) * i := by
  by_cases hi : i = 0
  · simp [hi]
  have h := loss hd r i
  have h' := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ (i:ℤ) by omega) hd.price_pos.le
  have h0 := hd.price_pos
  unfold rate price at *
  split at h <;> linarith

lemma budget (hd : Range d) :
    top d ≤ pay d ∧ top d + rate d ≤ pay d ∧
    wt d 2 + top d ≤ pay d + 2*price d ∧ 2*wt d 2 + top d ≤ pay d + 6*price d := by
  rw [wt_two hd]
  rcases hd.cases with rfl|rfl|rfl|rfl|rfl <;> unfold top pay rate price <;> decide

lemma free_budget (hd : Range d) {D r : ℕ} (hk : D ≤ r) :
    wt d r + rate d * D ≤ pay d + 2 * price d * D := by
  rcases hd.cases with rfl|rfl|rfl|rfl|rfl <;> unfold wt rate pay price <;> split_ifs <;> omega

set_option maxHeartbeats 600000 in
lemma marker_cost (hd : Range d) {u v x y : ℕ} (hx : 3 ≤ u) (hy : 3 ≤ v)
    (hx' : x ≤ u) (hy' : y ≤ v) (hu : u ≤ x+1) (hv : v ≤ y+1) :
    wt d 2 + wt d u + wt d v ≤ pay d + price d * (2*((x:ℤ)+y)-2) ∨
    d = 4 ∧ x+1 = u ∧ y+1 = v ∧ x ≤ 3 ∧ y ≤ 3 ∧
      wt d 2 + wt d u + wt d v ≤ pay d + price d * (2*((x:ℤ)+y)) := by
  rw [wt_two hd]
  rcases hd.cases with rfl|rfl|rfl|rfl|rfl <;> unfold wt pay price <;> split_ifs <;> omega

lemma cut_cost (hd : Range d) {r D : ℕ} (hi : 3 ≤ r) (hD : D ≤ r) (hn : r ≤ D+1)
    (hn' : d ≠ 4) :
    wt d r - price d * D ≤ 9*(d:ℤ) := by
  rcases hd.cases with rfl|rfl|rfl|rfl|rfl <;> unfold wt price <;> split_ifs <;> omega

end Gap.Order.Mid
