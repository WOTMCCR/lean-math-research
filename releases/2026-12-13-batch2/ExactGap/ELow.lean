module
public import EBridge

@[expose] public section
namespace Gap.Order.Three
open Finset SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {S T R A B U W : Finset V} {k : V → ℕ} {x y z : V}

variable {J L : Finset V} {n : ℕ}

lemma size_subadd (G : SimpleGraph V) [DecidableRel G.Adj] (k : V → ℕ) (A B : Finset V) :
    size G k (A ∪ B) ≤ size G k A + size G k B := by
  obtain ⟨U,hu,hf,hc⟩ := optimal G k (A ∪ B)
  have hb : U \ A ⊆ B := fun _ h => (mem_union.mp (hu (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2
  have h₁ := (hf.mono (show U ∩ A ⊆ U from inter_subset_left)).le_size inter_subset_right
  have h₂ := (hf.mono sdiff_subset).le_size hb
  rw [← hc,← card_inter_add_card_sdiff U A]
  exact Nat.add_le_add h₁ h₂

lemma low_cut (h : Tight G S 2) (hs : R ⊆ S) (he : ∃ v ∈ S, v ∉ R)
    (hb : edgesBetween G R (S \ R) ≤ 3) : Tight G R 1 := by
  intro A B hp
  by_contra! hn
  have hi : Islet G R (A ∪ B) := hp.join.symm ▸ Islet.refl G R
  have h₁ := h.boundary hs he hp.sub hp.left (hi.part (by omega))
  have h₂ := h.boundary hs he hp.flip.sub hp.right (hi.part' (by omega))
  have hh := edges_union G hp.dis (S \ R)
  rw [hp.join] at hh
  omega

lemma islet_low (h : Tight G S 2) (hs : R ⊆ S) (he : ∃ v ∈ S, v ∉ R)
    (hA : A ⊆ R) (hi : Islet G R A) (hb : edgesBetween G A (S \ R) ≤ 3) :
    Tight G A 1 := by
  obtain ⟨v,hv,hn⟩ := he
  rw [← hi.frontier hA hs] at hb
  exact low_cut h (hA.trans hs) ⟨v,hv,fun hu => hn (hA hu)⟩ hb

lemma double_cut (si : SI G k n) (h : Tight G S 2) (hS : S.card ≤ n) (hv : Valid G k S)
    (hs : R ⊆ S) (he : ∃ v ∈ S, v ∉ R) (hp : Split R A B) (hz : edgesBetween G A B = 0)
    (hb : edgesBetween G R (S \ R) ≤ 4) (hh : 4 * ((edgesBetween G R (S \ R) / 2 : ℕ):ℤ) ≤ val G k R) :
    ∃ U ⊆ R, U.card = size G k R ∧ Fits G k U ∧ edgesBetween G U (S \ R) = 0 := by
  have hi : Islet G R (A ∪ B) := by rw [hp.join];exact Islet.refl G R
  have h₁ := h.boundary hs he hp.sub hp.left (hi.part hz)
  have h₂ := h.boundary hs he hp.flip.sub hp.right (hi.part' hz)
  have h₃ := edges_union G hp.dis (S \ R)
  rw [hp.join] at h₃
  have ha := islet_low h hs he hp.sub (hi.part hz) (by omega)
  have hc := islet_low h hs he hp.flip.sub (hi.part' hz) (by omega)
  have hva := hv.mono (hp.sub.trans hs)
  have hvb := hv.mono (hp.flip.sub.trans hs)
  have hr := (card_le_card hs).trans hS
  have va := bound ha hva
  have vb := bound hc hvb
  have hu : val G k R ≤ val G k A + val G k B := by
    rw [← hp.join]
    exact phi_union_le (by decide) hp.dis hz
  have ra := si A (hp.lt.trans_le hr) hva ha (by omega)
  have rb := si B (hp.flip.lt.trans_le hr) hvb hc (by omega)
  obtain ⟨U,hU,cU,fU,eU⟩ := ra.robust (S \ R)
    (Disjoint.mono_left hp.sub disjoint_sdiff_self_right) (by omega)
  obtain ⟨W,hW,cW,fW,eW⟩ := rb.robust (S \ R)
    (Disjoint.mono_left hp.flip.sub disjoint_sdiff_self_right) (by omega)
  have hd := Disjoint.mono hU hW hp.dis
  refine ⟨U ∪ W,union_subset (hU.trans hp.sub) (hW.trans hp.flip.sub),?_,?_,?_⟩
  · rw [card_union_of_disjoint hd,cU,cW,← hp.join]
    exact le_antisymm (size_union_lower hp.dis hz) (size_subadd G k A B)
  · intro v hv'
    rw [inside_union _ hd]
    rcases mem_union.mp hv' with hv'|hv'
    · rw [inside_absent (fun y hy => no_cut hz v (hU hv') y (hW hy))]
      have := fU v hv'
      omega
    · rw [inside_absent (fun x hx a => no_cut hz x (hU hx) v (hW hv') a.symm)]
      have := fW v hv'
      omega
  · rw [edges_union _ hd]
    omega

lemma offer (si : SI G k n) (h : Tight G S 2) (hS : S.card ≤ n) (hv : Valid G k S)
    (hs : R ⊆ S) (he : ∃ v ∈ S, v ∉ R)
    (hb : edgesBetween G R (S \ R) ≤ 4) (hh : 4 * ((edgesBetween G R (S \ R) / 2 : ℕ):ℤ) ≤ val G k R) :
    ∃ U ⊆ R, U.card = size G k R ∧
      (∀ v ∈ U, inside G U v + inside G (S \ R) v + 2 ≤ k v) ∧
        edgesBetween G U (S \ R) ≤ edgesBetween G R (S \ R) - 2 ∧
        edgesBetween G U (S \ R) ≤ 1 := by
  by_cases hc : Tight G R 1
  · by_cases hr : R = ∅
    · rw [hr]
      exact ⟨∅,empty_subset _,le_antisymm (Nat.zero_le _) (size_le_card _ _ _),by simp,by simp [edgesBetween]⟩
    have hcut := h.sub hs (nonempty_iff_ne_empty.mpr hr) he
    have := bound hc (hv.mono hs)
    have hr' := card_lt_card ((ssubset_iff_of_subset hs).mpr he)
    have ra := si R (hr'.trans_le hS) (hv.mono hs) hc (by omega)
    obtain ⟨U,hu,cu,fu,eu⟩ := ra.robust (S \ R) disjoint_sdiff_self_right (by omega)
    exact ⟨U,hu,cu,fu,eu,by omega⟩
  unfold Tight at hc
  push Not at hc
  obtain ⟨A,B,hp,hz⟩ := hc
  obtain ⟨U,hu,cu,fu,eu⟩ := double_cut si h hS hv hs he hp (by omega) hb hh
  refine ⟨U,hu,cu,?_,by omega,by omega⟩
  intro v hv'
  rw [no_neighbor eu hv',Nat.add_zero]
  exact fu v hv'

lemma offer_out (si : SI G k n) (h : Tight G S 2) (hS : S.card ≤ n) (hv : Valid G k S)
    (ht : T ⊆ S) (hne : T.Nonempty) (hb : edgesBetween G T (S \ T) ≤ 4)
    (hh : 4 * ((edgesBetween G T (S \ T) / 2 : ℕ):ℤ) ≤ val G k (S \ T)) :
    ∃ U ⊆ S \ T, U.card = size G k (S \ T) ∧
      (∀ v ∈ U, inside G U v + inside G T v + 2 ≤ k v) ∧
        edgesBetween G T U ≤ edgesBetween G T (S \ T) - 2 ∧ edgesBetween G T U ≤ 1 := by
  obtain ⟨v,hv'⟩ := hne
  have he : S \ (S \ T) = T := by
    ext x
    by_cases hx : x ∈ T
    · simp [hx,ht hx]
    · simp [hx]
  have hc : edgesBetween G (S \ T) (S \ (S \ T)) = edgesBetween G T (S \ T) := by
    rw [he,edges_comm]
  have h' := offer si h hS hv (show S \ T ⊆ S from sdiff_subset)
    ⟨v,ht hv',fun hv₀ => (mem_sdiff.mp hv₀).2 hv'⟩ (by rwa [hc]) (by rwa [hc])
  rw [hc,he] at h'
  obtain ⟨U,hu,hc',hf,hb',hl⟩ := h'
  exact ⟨U,hu,hc',hf,by rwa [edges_comm],by rwa [edges_comm]⟩

lemma drop_free (ha : A ⊆ T) (ht : T ⊆ S) (hf : Fits G k A) (hz : edgesBetween G A (S \ T) = 0) :
    A.card + size G k (S \ T) ≤ size G k S := by
  obtain ⟨U,hu,hf',hc⟩ := optimal G k (S \ T)
  rw [← hc]
  exact union_free (ha.trans ht) (hu.trans sdiff_subset)
    (Disjoint.mono ha hu disjoint_sdiff_self_right) hf hf' (fun x hx y hy => no_cut hz x hx y (hu hy))

end Gap.Order.Three
