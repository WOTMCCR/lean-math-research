module
public import BareRealization

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

namespace Chord

variable {n i j : ℕ} (hn : 10 ≤ n)

include hn in
lemma base : 3 ≤ n := by omega

abbrev u := Belt.label (base hn) 0
abbrev v := Belt.label (base hn) 5

lemma u_val : (u hn).val = 0 := Belt.val _ (by omega)
lemma v_val : (v hn).val = 5 := Belt.val _ (by omega)
lemma ne : u hn ≠ v hn := fun h => by
  have he := congrArg Fin.val h
  rw [u_val,v_val] at he
  omega

def graph : SimpleGraph (Fin n) where
  Adj x y := (Belt.wheel (base hn)).Adj x y ∨
    (x = u hn ∧ y = v hn) ∨ (x = v hn ∧ y = u hn)
  symm := ⟨by
    rintro a b (h|h|h)
    · exact .inl h.symm
    · exact .inr (.inr h.symm)
    · exact .inr (.inl h.symm)⟩
  loopless := ⟨by
    rintro a (h|⟨e,f⟩|⟨e,f⟩)
    · exact h.ne rfl
    · exact ne hn (e.symm.trans f)
    · exact ne hn (f.symm.trans e)⟩

instance graph_dec : DecidableRel (graph hn).Adj := fun _ _ => by
  unfold graph;dsimp;infer_instance

lemma disjoint_chord : ¬(Belt.wheel (base hn)).Adj (u hn) (v hn) := by
  change ¬ ((v hn).val = right n (u hn).val ∨ (v hn).val = left n (u hn).val)
  rw [u_val,v_val]
  unfold right left
  split_ifs <;> omega

lemma connected : (graph hn).Connected := by
  apply joined_connected
  exact (joined_univ (Belt.connected (base hn))).transfer (fun _ _ _ _ h => .inl h)

lemma neighbours (x y : Fin n) :
    y ∈ (graph hn).neighborFinset x ↔ y ∈ (Belt.wheel (base hn)).neighborFinset x ∨
      (x = u hn ∧ y = v hn) ∨ (x = v hn ∧ y = u hn) := by
  rw [mem_neighborFinset,mem_neighborFinset]
  rfl

lemma degree (x : Fin n) :
    (graph hn).degree x = 2 + (if x = u hn then 1 else 0) + if x = v hn then 1 else 0 := by
  let G := Belt.wheel (base hn)
  rw [← card_neighborFinset_eq_degree]
  by_cases hu : x = u hn
  · subst x
    have hf : (graph hn).neighborFinset (u hn) = insert (v hn) (G.neighborFinset (u hn)) := by
      ext y
      rw [neighbours]
      simp [G,ne hn,or_comm]
    have hno : v hn ∉ G.neighborFinset (u hn) := (disjoint_chord hn) ∘
      (G.mem_neighborFinset _ _).mp
    rw [hf,card_insert_of_notMem hno,card_neighborFinset_eq_degree]
    simp [G,Belt.degree_two,ne hn]
  by_cases hv : x = v hn
  · subst x
    have hf : (graph hn).neighborFinset (v hn) = insert (u hn) (G.neighborFinset (v hn)) := by
      ext y
      rw [neighbours]
      simp [G,hu,or_comm]
    have hno : u hn ∉ G.neighborFinset (v hn) :=
      fun h => disjoint_chord hn ((G.mem_neighborFinset _ _).mp h).symm
    rw [hf,card_insert_of_notMem hno,card_neighborFinset_eq_degree]
    simp [G,Belt.degree_two,hu]
  have hf : (graph hn).neighborFinset x = G.neighborFinset x := by
    ext y
    rw [neighbours]
    simp only [G,hu,hv,false_and,or_false]
  rw [hf,card_neighborFinset_eq_degree]
  simp [G,Belt.degree_two,hu,hv]

lemma edge_card : (graph hn).edgeFinset.card = n+1 := by
  have hs := (graph hn).sum_degrees_eq_twice_card_edges
  simp_rw [degree hn] at hs
  rw [sum_add_distrib,sum_add_distrib] at hs
  simp at hs
  omega

def direct : Spine (graph hn) univ (u hn) (v hn) where
  k := 1
  val i := if i = 0 then u hn else v hn
  start := rfl
  last := rfl
  mem _ _ := mem_univ _
  inj := by
    intro a ha b hb h
    split_ifs at h <;> first | omega | exact (ne hn h).elim | exact (ne hn h.symm).elim
  edge := by
    intro i hi
    rw [show i = 0 by omega]
    exact .inr (.inl ⟨rfl,rfl⟩)

def short : Spine (graph hn) univ (u hn) (v hn) where
  k := 5
  val := Belt.label (base hn)
  start := rfl
  last := rfl
  mem _ _ := mem_univ _
  inj := by
    intro a ha b hb h
    exact (Belt.iff_eq (base hn) (by omega : a < n) (by omega : b < n)).mp h
  edge := by
    intro i hi
    refine .inl ?_
    have h := Belt.wheel_step (base hn) (by omega : i < n)
    rwa [show right n i = i+1 by unfold right;split <;> omega] at h

def back (n i : ℕ) := if i = 0 then 0 else n-i

include hn in
lemma back_lt (i : ℕ) : back n i < n := by
  unfold back;split <;> omega

def long : Spine (graph hn) univ (u hn) (v hn) where
  k := n-5
  val i := Belt.label (base hn) (back n i)
  start := rfl
  last := by rw [show back n (n-5) = 5 by unfold back;split <;> omega]
  mem _ _ := mem_univ _
  inj := by
    intro a ha b hb h
    have ht := (Belt.iff_eq (base hn) (back_lt hn a) (back_lt hn b)).mp h
    unfold back at ht;split_ifs at ht <;> omega
  edge := by
    intro i hi
    refine .inl (.inr ?_)
    rw [Belt.val _ (back_lt hn _),Belt.val _ (back_lt hn _)]
    rw [show back n (i+1) = n-(i+1) by simp [back]]
    by_cases hz : i = 0
    · subst i; simp [left,back]
    rw [show back n i = n-i by simp [back,hz]]
    rw [left,ite_eq_right (by omega : n-i ≠ 0)]
    omega

def arm (p : Fin 3) : Spine (graph hn) univ (u hn) (v hn) :=
  if p = 0 then direct hn else if p = 1 then short hn else long hn

lemma internal (p : Fin 3) (z : Fin n) (h : (arm hn p).Internal z) :
    (p = 1 ∧ z.val < 5) ∨ (p = 2 ∧ 5 < z.val) := by
  rcases Theta.cases3 p with rfl|rfl|rfl
  · obtain ⟨k,hk,hl,_⟩ := h
    change k < 1 at hl
    omega
  · obtain ⟨k,hk,hl,rfl⟩ := h
    change k < 5 at hl
    refine .inl ⟨rfl,?_⟩
    change (Belt.label (base hn) k).val < 5
    rwa [Belt.val _ (by omega : k < n)]
  · obtain ⟨k,hk,hl,rfl⟩ := h
    change k < n-5 at hl
    refine .inr ⟨rfl,?_⟩
    change 5 < (Belt.label (base hn) (back n k)).val
    rw [Belt.val _ (back_lt hn _)]
    unfold back;split <;> omega

def theta : Theta (graph hn) where
  a := u hn
  b := v hn
  ne := ne hn
  arm := arm hn
  apart := by
    intro p q h z hp hq
    rcases internal hn p z hp with ⟨he,ha⟩|⟨he,ha⟩ <;>
      rcases internal hn q z hq with ⟨hf,hb⟩|⟨hf,hb⟩ <;> omega
  simple := by
    intro p q hpq
    unfold arm
    split_ifs <;> simp only [direct,short,long] <;> omega

lemma pure (hl : n%4 = 2) : PureOneTheta (graph hn) := by
  refine ⟨theta hn,?_,?_,?_⟩
  · intro i
    change (arm hn i).k % 4 = 1
    unfold arm
    split_ifs <;> simp only [direct,short,long];omega
  · intro z
    by_cases hu : z = u hn
    · exact .inl hu
    by_cases hv : z = v hn
    · exact .inr (.inl hv)
    have haz : z.val ≠ 0 := fun e => hu (Fin.ext (e.trans (u_val hn).symm))
    have hbz : z.val ≠ 5 := fun e => hv (Fin.ext (e.trans (v_val hn).symm))
    by_cases h : z.val < 5
    · exact .inr (.inr ⟨1,z.val,by omega,show z.val < 5 from h,Belt.on (base hn) z⟩)
    · refine .inr (.inr ⟨2,n-z.val,by omega,show n-z.val < n-5 by omega,?_⟩)
      change Belt.label (base hn) (back n (n-z.val)) = z
      rw [show back n (n-z.val) = z.val by unfold back;split <;> omega,Belt.on]
  · change (graph hn).edgeFinset.card = 1+5+(n-5)
    rw [edge_card];omega


lemma bag : degreeMultiset (graph hn) =
    Multiset.replicate (n-2) 2 + Multiset.replicate 2 3 := by
  have hj := connected hn
  have hsmall : 1 < Fintype.card (Fin n) := by rw [Fintype.card_fin];omega
  obtain ⟨hc,he,h₁,h₃⟩ := degree_data (G:=graph hn)
  rw [Fintype.card_fin] at hc
  rw [edge_card] at he
  have hp : ∀ k ∈ degreeMultiset (graph hn), 0 < k := by
    intro k hk
    obtain ⟨x,_,rfl⟩ := Multiset.mem_map.mp hk
    exact positive hj hsmall x
  have hz : leaves (graph hn) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hh : (graph hn).degree x = 1 := (mem_filter.mp hx).2
    rw [degree] at hh
    omega
  have ht : univ.filter (fun x => (graph hn).degree x = 3) = {u hn,v hn} := by
    ext x
    simp only [mem_filter,mem_univ,true_and,degree,mem_insert,mem_singleton]
    by_cases h : x = u hn
    · subst x;simp [ne hn]
    by_cases k : x = v hn
    · subst x;simp [(ne hn).symm]
    simp [h,k]
  rw [ht,card_pair (ne hn)] at h₃
  rw [hz,card_empty] at h₁
  rw [theta_bag hp h₁ (by omega) h₃,hc]

end Chord
end Equality
