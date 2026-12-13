module
public import OBridge
public import OHood

@[expose] public section
namespace Gap.Order.Three
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {n : ℕ}

lemma cut_bound (ih : IH G n) (h : Tight G S 2) (hS : S.card ≤ n)
    (ht : T ⊆ S) (hp : ∃ x ∈ S, x ∉ T) (hv : Valid G k T) :
    val G k T ≤ 4 * ((edgesBetween G T (S \ T) / 2 : ℕ):ℤ) := by
  let p := fun A => Islet G T A → val G k A ≤ 4 * ((edgesBetween G A (S \ T) / 2 : ℕ):ℤ)
  suffices h' : p T from h' (.refl G T)
  apply discharge_splits (G:=G) (p:=p)
  · intro A ha hh hi
    by_cases he : A = ∅
    · subst A;unfold val;rw [phi_empty];omega
    have hlt : T.card < S.card := by
      apply card_lt_card
      refine ⟨ht,?_⟩
      obtain ⟨x,hx,hx'⟩ := hp
      exact fun h' => hx' (h' hx)
    have := h.boundary ht hp ha (nonempty_iff_ne_empty.mpr he) hi
    have := ih A k ((card_le_card ha).trans_lt (hlt.trans_le hS)) (hv.mono ha) hh
    omega
  · intro A B _ hd h0 hA hB hi
    have := hA (hi.part h0)
    have := hB (hi.part' h0)
    have hv' : val G k (A ∪ B) ≤ val G k A + val G k B := phi_union_le (by decide) hd h0
    rw [edges_union _ hd]
    omega

lemma local_cost (ih : IH G n) (h : Tight G S 2) (hS : S.card ≤ n) (hv : Valid G k S)
    (ha : A ⊆ T) (ht : T ⊆ S) (hne : T.Nonempty)
    (hx : ∀ v ∈ A, inside G A v + inside G (S \ T) v + 2 ≤ k v) :
    val G k S ≤ bill wt k T - 2 * edgesBetween G T S -
      2 * ((edgesBetween G T S % 2 : ℕ):ℤ) - 18*A.card + 5*edgesBetween G A (S \ T) := by
  obtain ⟨x,hx'⟩ := hne
  have hn : ∃ z ∈ S, z ∉ S \ T := ⟨x,ht hx',fun hm => (mem_sdiff.mp hm).2 hx'⟩
  have hr := cut_bound ih h hS sdiff_subset hn (hv.reduce ha ht)
  have he : S \ (S \ T) = T := by
    ext v
    by_cases h₁ : v ∈ T
    · simp [h₁,ht h₁]
    · simp [h₁]
  rw [he,edges_comm G (S \ T) T] at hr
  have hm : edgesBetween G T S % 2 = edgesBetween G T (S \ T) % 2 := by
    rw [edges_split _ ht]
    have := arcs_mod G T;omega
  have hb := bill_change G k wt A (S \ T) 5 (by
    intro v _
    unfold wt reduced
    split_ifs <;> omega)
  have hh := phi_choose hv ha ht hx wt 2 (by decide : (0:ℤ) ≤ 18)
  unfold val at *
  omega

lemma gate (ih : IH G n) (h : Tight G S 2) (hS : S.card ≤ n) (hv : Valid G k S)
    (ha : A ⊆ T) (ht : T ⊆ S) (hne : T.Nonempty)
    (hx : ∀ v ∈ A, inside G A v + inside G (S \ T) v + 2 ≤ k v)
    (hc : bill wt k T + 5*edgesBetween G A (S \ T) ≤
      2 * edgesBetween G T S + 2 * ((edgesBetween G T S % 2 : ℕ):ℤ) + 18*A.card + 4) :
    val G k S ≤ 4 := by
  have := local_cost ih h hS hv ha ht hne hx
  omega

end Gap.Order.Three
