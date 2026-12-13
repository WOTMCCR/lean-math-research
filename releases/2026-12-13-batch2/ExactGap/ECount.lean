module
public import ERobust
public import OProfile

@[expose] public section
namespace Gap.Order.Three
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {J L : Finset V} {n : ℕ}

variable {P : Finset (Finset V)}

def mult (P : Finset (Finset V)) (v : V) : ℕ :=
  ∑ A ∈ P, if v ∈ A then 1 else 0

lemma incidences (P : Finset (Finset V)) (S : Finset V) :
    ∑ v ∈ S, mult P v = ∑ A ∈ P, (S ∩ A).card := by
  unfold mult
  rw [sum_comm]
  exact sum_congr rfl fun A _ => by rw [sum_boole,Nat.cast_id,filter_mem_eq_inter]

lemma Pattern.mult_of_mem (hp : Pattern G k S P) (ha : A ∈ P) (hx : x ∈ A) :
    mult P x = 1 := by
  have he : P.filter (fun T => x ∈ T) = {A} := by
    ext B
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hB,hx'⟩
      by_contra! h
      exact Finset.disjoint_left.mp (hp.dis _ hB _ ha h) hx' hx
    · rintro rfl;exact ⟨ha,hx⟩
  rw [mult,sum_boole,Nat.cast_id,he,card_singleton]

lemma mult_zero (hx : ∀ A ∈ P, x ∉ A) : mult P x = 0 :=
  sum_eq_zero fun A hA => ite_eq_right (hx A hA)

variable [Fintype V]

lemma Pattern.degree_info (hp : Pattern G (fun v => G.degree v) univ P)
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (x : V) :
    G.degree x = 1 + 2*mult P x ∧
    ((if G.degree x = 1 then 1 else 0) : ℕ) + mult P x = 1 ∧
    (G.degree x = 1 ∨ G.degree x = 3) := by
  by_cases h : ∃ A ∈ P, x ∈ A
  · obtain ⟨A,hA,hx⟩ := h
    have hh : G.degree x = 3 := ((hp.tile A hA).2.2 x hx).1
    rw [hh,hp.mult_of_mem hA hx]
    decide
  push Not at h
  have hh : G.degree x = 1 := le_antisymm (hp.rest _ (mem_univ _) h) (positive hG hn _)
  rw [hh,mult_zero h]
  decide

lemma Pattern.total (hp : Pattern G (fun v => G.degree v) univ P) :
    ∑ v, mult P v = 4*P.card := by
  rw [incidences]
  rw [sum_congr rfl (g:=fun _ => 4) (by
    intro A hA
    rw [univ_inter,(hp.tile _ hA).2.1]),sum_const,smul_eq_mul,Nat.mul_comm]

lemma Pattern.statistics (hp : Pattern G (fun v => G.degree v) univ P)
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    2*G.edgeFinset.card = Fintype.card V + 8*P.card ∧
      (leaves G).card + 4*P.card = Fintype.card V := by
  have h₁ := sum_congr (rfl : (univ : Finset V) = univ) (fun v _ => (hp.degree_info hG hn v).1)
  have h₂ := sum_congr (rfl : (univ : Finset V) = univ) (fun v _ => (hp.degree_info hG hn v).2.1)
  rw [sum_add_distrib,← mul_sum,hp.total,sum_const,card_univ,smul_eq_mul,
    sum_degrees_eq_twice_card_edges] at h₁
  rw [sum_add_distrib,hp.total,sum_const,card_univ,smul_eq_mul,sum_boole,Nat.cast_id] at h₂
  unfold leaves
  omega

lemma full_count (h : Rigid G (fun v => G.degree v) univ)
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ∃ P : Finset (Finset V), Pattern G (fun v => G.degree v) univ P ∧
      Fintype.card V = 6*P.card+2 := by
  obtain ⟨P,hp,ha⟩ := h.tiling
  have he : arcs G univ = 2*G.edgeFinset.card := by
    unfold arcs
    rw [sum_congr rfl (g:=fun v => G.degree v) (fun _ _ =>
      inside_full fun _ _ => mem_univ _),sum_degrees_eq_twice_card_edges]
  rw [he,card_univ] at ha
  have := hp.statistics hG hn
  exact ⟨P,hp,by omega⟩

end Gap.Order.Three
