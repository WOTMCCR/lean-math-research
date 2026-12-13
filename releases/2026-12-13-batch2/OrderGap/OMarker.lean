module
public import OThreeCost

@[expose] public section
namespace Gap.Order.Three
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {n : ℕ}

lemma leave_one (ht : T ⊆ S) (ha : A ⊆ T) (hx : x ∈ T) (hn : x ∉ A) (a : G.Adj y x) :
    inside G A y + inside G (S \ T) y + 1 ≤ inside G S y := by
  have hsub : insert x A ⊆ T := insert_subset hx ha
  have hm := inside_mono (G:=G) hsub y
  rw [inside_insert _ hn,ite_eq_left a.symm] at hm
  have := inside_split G ht y
  omega

lemma two_cross (ht : ({x,y,z}:Finset V) ⊆ S) (hn : x ∉ ({y,z}:Finset V))
    (a : G.Adj x y) (b : G.Adj x z) :
    inside G ({y,z}:Finset V) y + inside G (S \ {x,y,z}) y + 1 ≤ inside G S y ∧
    inside G ({y,z}:Finset V) z + inside G (S \ {x,y,z}) z + 1 ≤ inside G S z := by
  have hu : ({y,z}:Finset V) ⊆ ({x,y,z}:Finset V) := subset_insert _ _
  exact ⟨leave_one ht hu (mem_insert_self _ _) hn a.symm,leave_one ht hu (mem_insert_self _ _) hn b.symm⟩

lemma bound_wt (r : ℕ) : wt r ≤ 14 := by unfold wt;split_ifs <;> omega

lemma marker (ih : IH G n) (h : Tight G S 2) (hS : S.card ≤ n) (hv : Valid G k S)
    (hn : 1 < S.card) (hx : x ∈ S) (hk : k x = 2) :
    val G k S ≤ 4 := by
  have hd : inside G S x = 2 := by
    have := h.degree hn hx
    have := hv x hx
    omega
  obtain ⟨y,z,hy,hz,a,b,hyz,hu⟩ := two_neigh hd
  obtain ⟨h0,ht,ha,he,_⟩ := pair_three_info hd a b hyz hu hx
  have hyt := h.degree hn hy
  have hzt := h.degree hn hz
  have hyk := hv y hy
  have hzk := hv z hz
  have hne : ({x,y,z}:Finset V).Nonempty := ⟨x,mem_insert_self _ _⟩
  have he₂ : wt (k x) = 9 := by rw [hk];rfl
  have hw₁ := bound_wt (k y)
  have hw₂ := bound_wt (k z)
  by_cases ht' : inside G S y = 2 ∧ inside G S z = 2 ∧ 3 ≤ k y ∧ 3 ≤ k z
  · have hh := two_cross ht h0 a b
    apply gate ih h hS hv (show ({y,z}:Finset V) ⊆ {x,y,z} from subset_insert _ _) ht hne
    · intro w hw
      rcases mem_insert.mp hw with hw|hw
      · subst w;omega
      · rw [mem_singleton.mp hw];omega
    · rw [bill_insert h0,bill_pair hyz,edges_pair _ hyz,card_pair hyz,he]
      omega
  · apply gate ih h hS hv (show ({x}:Finset V) ⊆ {x,y,z} by simp) ht hne
    · intro w hw
      rw [mem_singleton.mp hw,inside_self,ha,hk]
    · rw [bill_insert h0,bill_pair hyz,edges_single,ha,card_singleton,he]
      have hm (v : V) (hh : k v = 2) : wt (k v) = 9 := by rw [hh];rfl
      have u₁ := hm y
      have u₂ := hm z
      omega

end Gap.Order.Three
