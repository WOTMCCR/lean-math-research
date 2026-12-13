module
public import EClass

@[expose] public section
namespace Gap.Order.Three
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable [Fintype V]

lemma pattern_bill {P : Finset (Finset V)} (hp : Pattern G k univ P) :
    bill wt k univ = 4*(Fintype.card V:ℤ)+40*P.card := by
  have ht : ∑ v, mult P v = 4*P.card := by
    rw [incidences]
    rw [sum_congr rfl (g:=fun _ => 4) (by
      intro A hA
      rw [univ_inter,(hp.tile _ hA).2.1]),sum_const,smul_eq_mul,Nat.mul_comm]
  have hh (v : V) (_ : v ∈ univ) : wt (k v) = 4 + 10 * (mult P v:ℤ) := by
    by_cases h : ∃ A ∈ P, v ∈ A
    · obtain ⟨A,hA,hv⟩ := h
      rw [hp.mult_of_mem hA hv,((hp.tile A hA).2.2 v hv).1]
      decide
    push Not at h
    rw [mult_zero h,wt,ite_eq_left (hp.rest v (mem_univ _) h)]
    decide
  unfold bill
  rw [sum_congr rfl hh,sum_add_distrib,← mul_sum,← Nat.cast_sum,ht,sum_const,nsmul_eq_mul,card_univ]
  omega

theorem equality (hG : G.Connected) (hk : ∀ v, G.degree v ≤ k v) :
    (∀ U : Finset V, (∀ v ∈ U, (U.filter (G.Adj v)).card + 2 ≤ k v) →
      4*G.edgeFinset.card + 18*U.card + 3 ≤
      14*(univ.filter (fun v => 3 ≤ k v)).card +
      9*(univ.filter (fun v => k v = 2)).card +
      4*(univ.filter (fun v => k v ≤ 1)).card) ↔
    (∃ P : Finset (Finset V), G.edgeFinset.card+1 = Fintype.card V+P.card ∧
      (∀ A ∈ P, A.card = 4 ∧ ∀ v ∈ A, k v = 3 ∧ (A.filter (G.Adj v)).card = 2) ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      (∀ v, (∀ A ∈ P, v ∉ A) → k v ≤ 1)) := by
  have hv : Valid G k univ := fun v _ => (actual_valid G univ v (mem_univ _)).trans (hk v)
  have hh (v : V) (_ : v ∈ univ) : Three.wt (k v) =
      (if 3 ≤ k v then (14:ℤ) else 0) + (if k v = 2 then (9:ℤ) else 0) +
        (if k v ≤ 1 then (4:ℤ) else 0) := by
    unfold Three.wt;split_ifs <;> omega
  have he := sum_congr rfl hh
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,← sum_filter,
    sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at he
  constructor
  · intro hl
    obtain ⟨U,_,hf,hc⟩ := optimal G k univ
    have hm := hl U hf
    have hval : 3 ≤ val G k univ := by
      unfold val phi bill
      rw [arcs_univ,he]
      omega
    obtain ⟨P,hp,ha⟩ := (rigid (Tight.of_connected hG) hv hval).tiling
    rw [arcs_univ,card_univ] at ha
    exact ⟨P,by omega,fun A hA => (hp.tile A hA).2,hp.dis,fun v => hp.rest v (mem_univ v)⟩
  · rintro ⟨P,hc,ht,hd,hr⟩ U hf
    have hp : Pattern G k univ P := ⟨fun A hA => ⟨subset_univ _,ht _ hA⟩,hd,fun v _ => hr v⟩
    have hb := pattern_bill hp
    have hm := hp.max_pack (subset_univ U) hf
    unfold bill at hb
    rw [he] at hb
    omega

end Gap.Order.Three
