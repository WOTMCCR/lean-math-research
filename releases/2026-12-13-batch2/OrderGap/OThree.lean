module
public import OIslets

@[expose] public section
namespace Gap.Order.Three
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

def wt (u : ℕ) : ℤ := if u ≤ 1 then 4 else if u = 2 then 9 else 14

noncomputable abbrev val (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (S : Finset V) : ℤ :=
  phi G k wt 2 18 S

def IH (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) : Prop :=
  ∀ (T : Finset V) (j : V → ℕ), T.card < n → Valid G j T → Tight G T 1 → val G j T ≤ 4

variable {n : ℕ}

lemma inherit_bound {i : ℕ} (ih : IH G n) (h : Tight G S i) (hS : S.card ≤ n)
    (ht : T ⊆ S) (hp : ∃ x ∈ S, x ∉ T) (hv : Valid G k T)
    {g : ℤ} (hc : ∀ b : ℕ, i ≤ b → 4 ≤ g*b) :
    val G k T ≤ g * edgesBetween G T (S \ T) := by
  apply parts_bound (by decide : (0:ℤ) ≤ 18)
  intro A ha hh hi
  by_cases he : A = ∅
  · subst A
    rw [phi_empty]; simp [edgesBetween]
  have hlt : T.card < S.card := by
    apply card_lt_card
    refine ⟨ht,?_⟩
    obtain ⟨x,hx,hx'⟩ := hp
    exact fun h' => hx' (h' hx)
  have hi' := h.boundary ht hp ha (nonempty_iff_ne_empty.mpr he) hi
  exact (ih A k ((card_le_card ha).trans_lt (hlt.trans_le hS)) (hv.mono ha) hh).trans (hc _ hi')

lemma after_erase (ih : IH G n) (h : Tight G S 1) (hS : S.card ≤ n)
    (hv : Valid G k S) (hx : x ∈ S) :
    val G k (S.erase x) ≤ 4 * inside G S x := by
  rw [← off_neighbors hx]
  exact inherit_bound ih h hS (erase_subset _ _) ⟨x,hx,notMem_erase x S⟩
    (hv.mono (erase_subset _ _)) (by intro b hb;omega)

lemma forced (ih : IH G n) (h : Tight G S 1) (hS : S.card ≤ n)
    (hv : Valid G k S) (hx : x ∈ S) (hf : size G k (S.erase x) < size G k S) :
    val G k S ≤ wt (k x) - 18 := by
  have h₁ := after_erase ih h hS hv hx
  unfold val at *
  rw [phi_erase _ _ _ _ _ hx]
  omega

lemma free_point (ih : IH G n) (h : Tight G S 1) (hS : S.card ≤ n)
    (hv : Valid G k S) (hx : x ∈ S) (hf : -4 < val G k S) :
    ∃ U ⊆ S, Fits G k U ∧ U.card = size G k S ∧ x ∉ U := by
  obtain ⟨U,ha,hb,hc⟩ := optimal G k (S.erase x)
  have hle := size_mono G k (erase_subset x S)
  have h₁ : size G k S ≤ size G k (S.erase x) := by
    by_contra! ht
    have hf' := forced ih h hS hv hx ht
    unfold wt at hf'
    split at hf'
    · omega
    · split at hf' <;> omega
  exact ⟨U,ha.trans (erase_subset _ _),hb,by omega,fun he => notMem_erase x S (ha he)⟩

lemma opt_disjoint (hd : Disjoint A B) (h0 : edgesBetween G A B = 0)
    (h₁ : U ⊆ A) (h₂ : W ⊆ B) (h₃ : Fits G k U) (h₄ : Fits G k W) :
    Fits G k (U ∪ W) := by
  have hd' := Disjoint.mono h₁ h₂ hd
  intro v hv
  rw [inside_union _ hd']
  rcases mem_union.mp hv with hv|hv
  · rw [inside_absent (fun y hy => no_cut h0 _ (h₁ hv) _ (h₂ hy)),Nat.add_zero]
    exact h₃ v hv
  · rw [inside_absent (fun y hy a => no_cut h0 _ (h₁ hy) _ (h₂ hv) a.symm),Nat.zero_add]
    exact h₄ v hv

lemma size_union_upper (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (A B : Finset V) :
    size G k (A ∪ B) ≤ size G k A + size G k B := by
  obtain ⟨U,hu,hf,he⟩ := optimal G k (A ∪ B)
  have h₁ := (hf.mono (show U ∩ A ⊆ U from inter_subset_left)).le_size inter_subset_right
  have h₂ := (hf.mono (show U \ A ⊆ U from sdiff_subset)).le_size
    (show U \ A ⊆ B from fun _ hx =>
      (mem_union.mp (hu (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2)
  have := card_inter_add_card_sdiff U A
  omega

end Gap.Order.Three
