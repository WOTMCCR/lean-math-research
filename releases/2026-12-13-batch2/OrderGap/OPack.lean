module
public import OEdges

@[expose] public section
namespace Gap.Order
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

def Valid (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (S : Finset V) : Prop :=
  ∀ x ∈ S, inside G S x ≤ k x

def Fits (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (U : Finset V) : Prop :=
  ∀ x ∈ U, inside G U x + 2 ≤ k x

noncomputable def size (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (S : Finset V) : ℕ := by
  classical exact (S.powerset.filter (Fits G k)).sup card

omit [DecidableEq V] in
lemma Valid.mono (h : Valid G k S) (ha : A ⊆ S) : Valid G k A :=
  fun x hx => (inside_mono ha x).trans (h x (ha hx))

omit [DecidableEq V] in
lemma Fits.mono (h : Fits G k S) (ha : A ⊆ S) : Fits G k A :=
  fun x hx => (Nat.add_le_add_right (inside_mono ha x) 2).trans (h x (ha hx))

omit [DecidableEq V] in
lemma Fits.le_size (hu : Fits G k U) (hs : U ⊆ S) : U.card ≤ size G k S := by
  classical
  unfold size
  exact le_sup (f:=card) (mem_filter.mpr ⟨mem_powerset.mpr hs,hu⟩)

omit [DecidableEq V] in
lemma optimal (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (S : Finset V) :
    ∃ U ⊆ S, Fits G k U ∧ U.card = size G k S := by
  classical
  let L := S.powerset.filter (Fits G k)
  have hne : L.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset S),by simp [Fits]⟩⟩
  obtain ⟨U,hm,hmax⟩ := exists_max_image L card hne
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hm
  exact ⟨U,mem_powerset.mp h₁,h₂,le_antisymm (h₂.le_size (mem_powerset.mp h₁)) (Finset.sup_le hmax)⟩

omit [DecidableEq V] in
lemma size_mono (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (h : A ⊆ S) :
    size G k A ≤ size G k S := by
  obtain ⟨U,hs,hf,he⟩ := optimal G k A
  rw [← he]
  exact hf.le_size (hs.trans h)

omit [DecidableEq V] in
lemma size_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (S : Finset V) :
    size G k S ≤ S.card := by
  obtain ⟨U,hs,_,he⟩ := optimal G k S
  rw [← he]
  exact card_le_card hs

lemma union_bound (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B)
    (h₁ : ∀ v ∈ A, inside G A v + inside G B v + 2 ≤ k v)
    (h₂ : ∀ v ∈ B, inside G B v + inside G A v + 2 ≤ k v) :
    A.card + B.card ≤ size G k S := by
  rw [← card_union_of_disjoint hd]
  apply Fits.le_size _ (union_subset ha hb)
  intro v hv
  rw [inside_union G hd]
  rcases mem_union.mp hv with hv|hv
  · exact h₁ v hv
  rw [Nat.add_comm (inside G A v)]
  exact h₂ v hv

lemma union_free (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B)
    (h₁ : Fits G k A) (h₂ : Fits G k B)
    (hn : ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y) :
    A.card + B.card ≤ size G k S := by
  apply union_bound ha hb hd
  · intro x hx
    rw [inside_absent (hn x hx),Nat.add_zero]
    exact h₁ x hx
  · intro y hy
    rw [inside_absent (fun x hx a => hn x hx y hy a.symm),Nat.add_zero]
    exact h₂ y hy

def reduced (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (A : Finset V) (v : V) : ℕ :=
  k v - inside G A v

lemma Valid.reduce (h : Valid G k S) (hj : A ⊆ T) (ht : T ⊆ S) :
    Valid G (reduced G k A) (S \ T) := by
  intro v hv
  have := h v (mem_sdiff.mp hv).1
  have := inside_split G ht v
  have := inside_mono (G:=G) hj v
  unfold reduced
  omega

lemma choose_extend (h : Valid G k S) (ha : A ⊆ T) (ht : T ⊆ S)
    (hx : ∀ v ∈ A, inside G A v + inside G (S \ T) v + 2 ≤ k v) :
    A.card + size G (reduced G k A) (S \ T) ≤ size G k S := by
  obtain ⟨U,hs,hf,he⟩ := optimal G (reduced G k A) (S \ T)
  rw [← he]
  apply union_bound (ha.trans ht) (hs.trans sdiff_subset)
    (Disjoint.mono ha hs disjoint_sdiff_self_right)
  · intro v hv
    have := hx v hv
    have := inside_mono (G:=G) hs v
    omega
  · intro v hv
    have hm := hf v hv
    unfold reduced at hm
    have hle := (inside_mono (G:=G) (ha.trans ht) v).trans (h v (mem_sdiff.mp (hs hv)).1)
    omega

end Gap.Order
