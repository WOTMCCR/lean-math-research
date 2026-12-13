module
public import OSplit

@[expose] public section
namespace Gap.Order
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

def Islet (G : SimpleGraph V) (S A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ S, G.Adj x y → y ∈ A

omit [DecidableEq V] in
lemma Islet.refl (G : SimpleGraph V) (S : Finset V) : Islet G S S :=
  fun _ _ _ hy _ => hy

lemma Islet.part (h : Islet G S (A ∪ B)) (h0 : edgesBetween G A B = 0) :
    Islet G S A := by
  intro x hx y hy a
  exact (mem_union.mp (h x (mem_union_left _ hx) y hy a)).resolve_right
    (fun hB => no_cut h0 x hx y hB a)

lemma Islet.part' (h : Islet G S (A ∪ B)) (h0 : edgesBetween G A B = 0) :
    Islet G S B :=
  Islet.part (by rwa [union_comm]) (by rwa [edges_comm])

lemma Islet.frontier (h : Islet G T A) (ha : A ⊆ T) (ht : T ⊆ S) :
    edgesBetween G A (S \ A) = edgesBetween G A (S \ T) := by
  have hne : edgesBetween G A (T \ A) = 0 := by
    apply edges_zero
    intro x hx y hy a
    exact (mem_sdiff.mp hy).2 (h x hx y (mem_sdiff.mp hy).1 a)
  have he : S \ A = (T \ A) ∪ (S \ T) := by
    ext y
    simp only [mem_sdiff,mem_union]
    by_cases hy : y ∈ T
    · simp [hy,ht hy]
    · have hh : y ∉ A := fun hz => hy (ha hz)
      simp [hy,hh]
  have hd : Disjoint (T \ A) (S \ T) :=
    Disjoint.mono_left sdiff_subset disjoint_sdiff_self_right
  rw [he,edges_union_right _ hd,hne,zero_add]

lemma Tight.boundary {j : ℕ} (h : Tight G S j) (ht : T ⊆ S)
    (hpr : ∃ x ∈ S, x ∉ T) (ha : A ⊆ T) (hA : A.Nonempty) (hi : Islet G T A) :
    j ≤ edgesBetween G A (S \ T) := by
  obtain ⟨x,hx,hn⟩ := hpr
  rw [← hi.frontier ha ht]
  exact h.sub (ha.trans ht) hA ⟨x,hx,fun hh => hn (ha hh)⟩

lemma parts_bound {w : ℕ → ℤ} {a b c : ℤ} (hb : 0 ≤ b)
    (good : ∀ A ⊆ T, Tight G A 1 → Islet G T A → phi G k w a b A ≤ c * edgesBetween G A U) :
    phi G k w a b T ≤ c * edgesBetween G T U := by
  suffices h : Islet G T T → phi G k w a b T ≤ c * edgesBetween G T U from h (.refl G T)
  apply discharge_splits (G:=G) (p:=fun A => Islet G T A → phi G k w a b A ≤ c * edgesBetween G A U)
  · exact good
  intro A B _ hd h0 hA hB hi
  rw [edges_union _ hd,Nat.cast_add,mul_add]
  exact (phi_union_le hb hd h0).trans
    (add_le_add (hA (hi.part h0)) (hB (hi.part' h0)))

end Gap.Order
