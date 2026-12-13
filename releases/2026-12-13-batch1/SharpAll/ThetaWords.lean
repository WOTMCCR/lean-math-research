module
public import ThetaIsolation

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

/-- Four possible choices of the two disjoint adjacent-pair packings,
one packing on each parity of a 4k+1 edge path. -/
lemma word_cost (d : ℕ → ℕ) (k : ℕ)
    (hh : ∀ i < 4*k, 1 ≤ d i + d (i+2)) :
    2*k + (d (4*k) - d 0) + (d 1 - d (4*k+1)) ≤
      ∑ i ∈ range (4*k), d (i+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hi := ih (fun i h => hh i (by omega))
    have h₀ := hh (4*k) (by omega)
    have h₁ := hh (4*k+1) (by omega)
    have h₂ := hh (4*k+2) (by omega)
    have h₃ := hh (4*k+3) (by omega)
    rw [show 4*(k+1) = 4*k+1+1+1+1 by omega,
      sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ]
    simp only [Nat.add_assoc, Nat.reduceAdd] at h₀ h₁ h₂ h₃ ⊢
    omega

variable {V : Type*} {G : SimpleGraph V} [Fintype V] [DecidableEq V]
  [DecidableRel G.Adj] {T : Theta G} {D : Finset V}

namespace Theta

def bit (D : Finset V) (x : V) : ℕ := if x ∈ D then 1 else 0
def firstTax (T : Theta G) (D : Finset V) (p : Fin 3) :=
  bit D ((T.arm p).val 1) - bit D T.b
def lastTax (T : Theta G) (D : Finset V) (p : Fin 3) :=
  bit D ((T.arm p).val ((T.arm p).k-1)) - bit D T.a

lemma arm_cost (hu : T.uniform 1) (h : T.verts = univ) (hm : G.edgeFinset.card = T.size)
    (hd : ∀ v, Sees G D v) (p : Fin 3) :
    2*((T.arm p).k/4) + T.lastTax D p + T.firstTax D p ≤
    ∑ x ∈ (T.arm p).middle, bit D x := by
  have hp := hu p
  have hl : (T.arm p).k = 4*((T.arm p).k/4)+1 := by omega
  let d := fun i => bit D ((T.arm p).val i)
  have hp' : ∀ i < 4*((T.arm p).k/4), 1 ≤ d i + d (i+2) := by
    intro i hi
    obtain ⟨y,hy,ha⟩ := hd ((T.arm p).val (i+1))
    rcases T.middle_neighbor h hm p (i:=i+1) (by omega) (by omega) ha with rfl|rfl
    · simp only [Nat.add_sub_cancel] at hy
      simp [d,bit,hy]
    · have hh : (T.arm p).val (i+2) ∈ D := hy
      simp [d,bit,hh]
  have he := word_cost d _ hp'
  unfold d at he
  rw [(T.arm p).start,← hl,(T.arm p).last,
    show 4*((T.arm p).k/4) = (T.arm p).k-1 by omega] at he
  rw [Spine.sum_middle]
  exact he

omit [DecidableRel G.Adj] in
lemma tax_add {f : Fin 3 → ℕ} {b : ℕ} (h : 1 ≤ b ∨ ∃ p, 1 ≤ f p) :
    1 ≤ b + f 0 + f 1 + f 2 := by
  rcases h with hb | ⟨p,hp⟩
  · omega
  · rcases cases3 p with rfl|rfl|rfl <;> omega

lemma first_add (T : Theta G) (h : T.verts = univ) (hm : G.edgeFinset.card = T.size)
    (hd : ∀ v, Sees G D v) :
    1 ≤ bit D T.b + T.firstTax D 0 + T.firstTax D 1 + T.firstTax D 2 := by
  apply tax_add
  by_cases hb : T.b ∈ D
  · left;simp [bit,hb]
  obtain ⟨y,hy,ha⟩ := hd T.a
  obtain ⟨p,rfl⟩ := T.first_neighbor h hm ha
  right
  exact ⟨p,by simp [firstTax,bit,hb,hy]⟩

lemma last_add (T : Theta G) (h : T.verts = univ) (hm : G.edgeFinset.card = T.size)
    (hd : ∀ v, Sees G D v) :
    1 ≤ bit D T.a + T.lastTax D 0 + T.lastTax D 1 + T.lastTax D 2 := by
  apply tax_add
  by_cases ha : T.a ∈ D
  · left;simp [bit,ha]
  obtain ⟨y,hy,ha'⟩ := hd T.b
  obtain ⟨p,rfl⟩ := T.last_neighbor h hm ha'
  right
  exact ⟨p,by simp [lastTax,bit,ha,hy]⟩

lemma lower (hu : T.uniform 1) (h : T.verts = univ) (hm : G.edgeFinset.card = T.size)
    (hd : ∀ v, Sees G D v) : T.size < 2*D.card := by
  have h₀ := arm_cost hu h hm hd 0
  have h₁ := arm_cost hu h hm hd 1
  have h₂ := arm_cost hu h hm hd 2
  have ha := T.first_add h hm hd
  have hb := T.last_add h hm hd
  have hc := T.sum_verts (bit D)
  have he : ∑ v ∈ T.verts, bit D v = D.card := by
    rw [h]
    simp [bit]
  rw [he] at hc
  have hp := hu 0
  have hq := hu 1
  have hr := hu 2
  unfold size
  omega

lemma sufficient (hg : G.Connected) (h : PureOneTheta G) :
    G.totalDominationNumber = G.annihilationNumber + 1 := by
  obtain ⟨T,hu,hv,hm⟩ := h
  have he : T.verts = univ := eq_univ_iff_forall.mpr (fun v => mem_verts.mpr (hv v))
  have hn := T.order
  rw [sharp_iff hg hn, T.no_leaf he,Nat.add_zero,hm]
  obtain ⟨D,hd,hc⟩ := dom_minimum hg (by omega)
  rw [← hc]
  exact lower (T:=T) hu he hm (D:=D) hd

end Theta
end Equality
