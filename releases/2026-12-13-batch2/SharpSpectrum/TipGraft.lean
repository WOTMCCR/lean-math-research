module
public import DegreeTallies

@[expose] public section

namespace Equality
open Finset SimpleGraph Total

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {U : Finset V}
  {x y z v w : V}

structure Fresh4 (U : Finset V) where
  a : V
  b : V
  c : V
  d : V
  ha : a ∉ U
  hb : b ∉ insert a U
  hc : c ∉ insert b (insert a U)
  hd : d ∉ insert c (insert b (insert a U))

namespace Fresh4

variable (F : Fresh4 U)

abbrev L := insert F.a U
abbrev M := insert F.b F.L
abbrev N := insert F.c F.M
abbrev W := insert F.d F.N

lemma subL : U ⊆ F.L := subset_insert _ _
lemma subM : U ⊆ F.M := Subset.trans F.subL (subset_insert _ _)
lemma subN : U ⊆ F.N := Subset.trans F.subM (subset_insert _ _)
lemma subW : U ⊆ F.W := Subset.trans F.subN (subset_insert _ _)
lemma aL : F.a ∈ F.L := mem_insert_self _ _
lemma aM : F.a ∈ F.M := mem_insert_of_mem F.aL
lemma aN : F.a ∈ F.N := mem_insert_of_mem F.aM
lemma bM : F.b ∈ F.M := mem_insert_self _ _
lemma bN : F.b ∈ F.N := mem_insert_of_mem F.bM
lemma cN : F.c ∈ F.N := mem_insert_self _ _
lemma dW : F.d ∈ F.W := mem_insert_self _ _
lemma bn : F.b ∉ U := fun h => F.hb (F.subL h)
lemma cn : F.c ∉ U := fun h => F.hc (F.subM h)
lemma dn : F.d ∉ U := fun h => F.hd (F.subN h)

lemma card : F.W.card = U.card+4 := by
  rw [W,card_insert_of_notMem F.hd,card_insert_of_notMem F.hc,
    card_insert_of_notMem F.hb,card_insert_of_notMem F.ha]

lemma exists_four [Fintype V] (h : U.card + 4 ≤ Fintype.card V) :
    Nonempty (Fresh4 U) := by
  obtain ⟨a,ha⟩ := size_of_room (U:=U) (by omega)
  obtain ⟨b,hb⟩ := size_of_room (U:=insert a U) (by rw [card_insert_of_notMem ha];omega)
  obtain ⟨c,hc⟩ := size_of_room (U:=insert b (insert a U)) (by
    rw [card_insert_of_notMem hb,card_insert_of_notMem ha];omega)
  obtain ⟨d,hd⟩ := size_of_room (U:=insert c (insert b (insert a U))) (by
    rw [card_insert_of_notMem hc,card_insert_of_notMem hb,card_insert_of_notMem ha];omega)
  exact ⟨⟨a,b,c,d,ha,hb,hc,hd⟩⟩

abbrev GA (G : SimpleGraph V) (x : V) := put G F.a {x}
abbrev GB (G : SimpleGraph V) (x : V) := put (F.GA G x) F.b {F.a}
abbrev GC (G : SimpleGraph V) (x : V) := put (F.GB G x) F.c {F.b}
def endset (y : V) (t : Bool) : Finset V := if t then {F.c,y} else {F.c}
abbrev update (G : SimpleGraph V) (x y : V) (t : Bool) :=
  put (F.GC G x) F.d (F.endset y t)

variable {t : Bool}

lemma mem_end : v ∈ F.endset y t ↔ v = F.c ∨ (t = true ∧ v = y) := by
  cases t <;> simp [endset]

lemma end_sub (hy : y ∈ U) : F.endset y t ⊆ F.N := by
  intro v hv
  rcases F.mem_end.mp hv with e | ⟨_,e⟩
  · exact e ▸ F.cN
  · exact e ▸ F.subN hy

lemma end_card (hy : y ∈ U) : (F.endset y t).card = if t then 2 else 1 := by
  cases t
  · exact card_singleton _
  · exact card_pair ((diff_fresh hy F.cn).symm)

lemma joined (h : Joined G U) (hx : x ∈ U) (hy : y ∈ U) :
    Joined (F.update G x y t) F.W :=
  put_joined (put_joined (put_joined (put_joined h F.ha (singleton_subset_iff.mpr hx)
    (singleton_nonempty _)) F.hb (singleton_subset_iff.mpr F.aL) (singleton_nonempty _))
      F.hc (singleton_subset_iff.mpr F.bM) (singleton_nonempty _))
    F.hd (F.end_sub hy) ⟨_,F.mem_end.mpr (.inl rfl)⟩

lemma old_adj (hv : v ∈ U) (hw : w ∈ U) :
    (F.update G x y t).Adj v w ↔ G.Adj v w := by
  rw [update,put_old (diff_fresh (F.subN hv) F.hd) (diff_fresh (F.subN hw) F.hd),
    GC,put_old (diff_fresh (F.subM hv) F.hc) (diff_fresh (F.subM hw) F.hc),
    GB,put_old (diff_fresh (F.subL hv) F.hb) (diff_fresh (F.subL hw) F.hb),
    GA,put_old (diff_fresh hv F.ha) (diff_fresh hw F.ha)]

variable [DecidableRel G.Adj]

lemma before_d (hv : v ∈ U) :
    inside (F.GC G x) F.N v = inside G U v + if v = x then 1 else 0 := by
  rw [old_degree F.hc (F.subM hv),old_degree F.hb (F.subL hv),old_degree F.ha hv]
  simp [diff_fresh hv F.ha,diff_fresh hv F.bn]

lemma old_inside (hv : v ∈ U) :
    inside (F.update G x y t) F.W v = inside G U v + (if v = x then 1 else 0) +
      (if t = true ∧ v = y then 1 else 0) := by
  rw [old_degree F.hd (F.subN hv),F.before_d hv]
  simp [F.mem_end,diff_fresh hv F.cn]

lemma degree_a (hx : x ∈ U) : inside (F.GA G x) F.L F.a = 1 :=
  (put_degree F.ha (singleton_subset_iff.mpr hx)).trans (card_singleton _)

lemma degree_b : inside (F.GB G x) F.M F.b = 1 :=
  (put_degree F.hb (singleton_subset_iff.mpr F.aL)).trans (card_singleton _)

lemma degree_c : inside (F.GC G x) F.N F.c = 1 :=
  (put_degree F.hc (singleton_subset_iff.mpr F.bM)).trans (card_singleton _)

lemma new_inside (hx : x ∈ U) (hy : y ∈ U) (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : Bool) :
    inside (F.update G x y t) F.W F.a = 2 ∧ inside (F.update G x y t) F.W F.b = 2 ∧
    inside (F.update G x y t) F.W F.c = 2 ∧
      inside (F.update G x y t) F.W F.d = (if t then 2 else 1) := by
  have ha := diff_fresh F.aM F.hc
  have hb := diff_fresh F.bM F.hc
  have had := (diff_fresh hy F.ha).symm
  have hbd := (diff_fresh hy F.bn).symm
  simp only [update,W,old_degree F.hd F.aN,old_degree F.hd F.bN,old_degree F.hd F.cN,
    put_degree F.hd (F.end_sub hy),F.mem_end,F.end_card hy,ha,hb,had,hbd]
  rw [old_degree F.hc F.aM,old_degree F.hc F.bM,F.degree_c,
      old_degree F.hb F.aL,F.degree_a hx,F.degree_b]
  simp [diff_fresh F.aL F.hb]

lemma tally_change (hx : x ∈ U) (hy : y ∈ U) (hxy : G.Adj x y)
    (hx1 : inside G U x = 1) (hy2 : inside G U y = 2) (i : ℕ) :
    tally (F.update G x y t) F.W i + unitAt i 1 =
      tally G U i + 4 * unitAt i 2 + unitAt i (if t then 3 else 1) := by
  have h₁ := tally_one (G:=G) F.ha hx i
  have h₂ := tally_one (G:=F.GA G x) F.hb F.aL i
  have h₃ := tally_one (G:=F.GB G x) F.hc F.bM i
  rw [hx1] at h₁
  rw [F.degree_a hx] at h₂
  rw [F.degree_b] at h₃
  have h₄ := tally_put (G:=F.GC G x) F.hd (F.end_sub (t:=t) hy) i
  have hy' : inside (F.GC G x) F.N y = 2 := by
    rw [F.before_d hy,hy2,ite_eq_right hxy.ne.symm]
  have hn : F.c ∉ ({y} : Finset V) := by
    simp [(diff_fresh hy F.cn).symm]
  change tally (put (F.GC G x) F.d (F.endset y t)) (insert F.d F.N) i + _ = _
  cases t
  · simp only [endset,Bool.false_eq_true,↓reduceIte,sum_singleton,card_singleton,
      F.degree_c,show 1+1 = 2 by rfl] at h₄ ⊢
    dsimp only [GA,GB,GC,L,M,N] at h₁ h₂ h₃ h₄ ⊢
    simp only [show (1:ℕ)+1 = 2 by rfl] at h₁ h₂ h₃
    linarith only [h₁,h₂,h₃,h₄]
  · simp only [endset,↓reduceIte,sum_insert hn,sum_singleton,
      card_pair (diff_fresh hy F.cn).symm,F.degree_c,hy',show 1+1 = 2 by rfl,
      show 2+1 = 3 by rfl] at h₄ ⊢
    dsimp only [GA,GB,GC,L,M,N] at h₁ h₂ h₃ h₄ ⊢
    simp only [show (1:ℕ)+1 = 2 by rfl] at h₁ h₂ h₃
    linarith only [h₁,h₂,h₃,h₄]

end Fresh4
end Equality
