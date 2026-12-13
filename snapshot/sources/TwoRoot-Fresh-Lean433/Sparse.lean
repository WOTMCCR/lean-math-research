import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Six supporting faces force a hexagon

Each of three pairs of opposite faces contains at least four points.
With at most seven support points, any two such pairs intersect. After
reflection we may require the first face to be the low one.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

namespace Hexagon
abbrev Grid := ℕ × ℕ
def wt (x : Grid) := x.1+x.2
def Twins (S : Finset Grid) (f : Grid → ℕ) (v : ℕ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ f x = v ∧ f y = v

def Mirror (S : Finset Grid) (j k : ℕ) : Prop :=
  ∀ z ∈ S, ∃ z' ∈ S, z.1+z'.1=2*j ∧ z.2+z'.2=2*k

variable {S : Finset Grid} {j k u U v V w W : ℕ}
variable {f g : Grid → ℕ}

def Opp (S : Finset Grid) (f : Grid → ℕ) (u U : ℕ) : Prop :=
  u < U ∧ Twins S f u ∧ Twins S f U

theorem four (h : Opp S f u U) :
    4 ≤ (S.filter fun x => f x = u ∨ f x = U).card := by
  obtain ⟨hu,⟨a,ha,b,hb,hab,ea,eb⟩,⟨c,hc,d,hd,hcd,ec,ed⟩⟩ := h
  have hsub : ({a,b,c,d} : Finset Grid) ⊆ S.filter fun x => f x = u ∨ f x = U := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact Finset.mem_filter.mpr ⟨ha,Or.inl ea⟩
    · exact Finset.mem_filter.mpr ⟨hb,Or.inl eb⟩
    · exact Finset.mem_filter.mpr ⟨hc,Or.inr ec⟩
    · exact Finset.mem_filter.mpr ⟨hd,Or.inr ed⟩
  have ne {x y : Grid} (h1 : f x = u) (h2 : f y = U) : x ≠ y := by
    intro he;rw [he,h2] at h1;omega
  have h4 : ({a,b,c,d} : Finset Grid).card = 4 := by
    rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem,Finset.card_singleton]
    all_goals simp [hab,hcd,ne ea ec,ne ea ed,ne eb ec,ne eb ed]
  exact h4 ▸ Finset.card_le_card hsub

theorem meet (hs : S.card ≤ 7) (hf : Opp S f u U) (hg : Opp S g v V)
    (hm : ∀ x ∈ S, ∃ y ∈ S, f x + f y = u+U ∧ g x + g y = v+V) :
    ∃ x ∈ S, f x = u ∧ (g x = v ∨ g x = V) := by
  let A := S.filter fun x => f x = u ∨ f x = U
  let B := S.filter fun x => g x = v ∨ g x = V
  have h1 : 4 ≤ A.card := four hf
  have h2 : 4 ≤ B.card := four hg
  have h3 : (A ∪ B).card ≤ S.card := Finset.card_le_card
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have h4 := Finset.card_union_add_card_inter A B
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (A ∩ B).card by omega)
  obtain ⟨hax,hbx⟩ := Finset.mem_inter.mp hx
  obtain ⟨hx,ex⟩ := Finset.mem_filter.mp hax
  have ey := (Finset.mem_filter.mp hbx).2
  rcases ex with ex|ex
  · exact ⟨x,hx,ex,ey⟩
  obtain ⟨y,hy,hfx,hgx⟩ := hm x hx
  exact ⟨y,hy,by omega,by omega⟩

theorem flip (hm : Mirror S j k) (h : Twins S f u)
    (he : ∀ x y : Grid, x.1+y.1=2*j → x.2+y.2=2*k → f x+f y=u+U) :
    Twins S f U := by
  obtain ⟨x,hx,y,hy,hxy,ex,ey⟩ := h
  obtain ⟨r,hr,hr1,hr2⟩ := hm x hx
  obtain ⟨s,hs,hs1,hs2⟩ := hm y hy
  have hx' := he x r hr1 hr2
  have hy' := he y s hs1 hs2
  refine ⟨r,hr,s,hs,?_,by omega,by omega⟩
  intro e;subst s
  exact hxy (Prod.ext (by omega) (by omega))

theorem span_bounds (h1 : Twins S Prod.fst u) (h2 : Twins S Prod.snd v)
    (h3 : Twins S wt w)
    (bounds : ∀ x ∈ S, u ≤ x.1 ∧ x.1 ≤ U ∧ v ≤ x.2 ∧ x.2 ≤ V ∧ w ≤ wt x) :
    u+v < w ∧ w < u+V ∧ w < U+v := by
  refine ⟨?_,?_,?_⟩
  · obtain ⟨x,hx,y,hy,hn,ex,ey⟩ := h3
    have hx' := bounds x hx
    have hy' := bounds y hy
    unfold wt at *
    by_contra he
    exact hn (Prod.ext (by omega) (by omega))
  · obtain ⟨x,hx,y,hy,hn,ex,ey⟩ := h1
    have hx' := bounds x hx
    have hy' := bounds y hy
    unfold wt at *
    by_contra he
    exact hn (Prod.ext (by omega) (by omega))
  · obtain ⟨x,hx,y,hy,hn,ex,ey⟩ := h2
    have hx' := bounds x hx
    have hy' := bounds y hy
    unfold wt at *
    by_contra he
    exact hn (Prod.ext (by omega) (by omega))

#print axioms meet
#print axioms span_bounds
end Hexagon

/-!
# Coordinates and exact cardinality of the support
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2400000

namespace Hexagon

variable {S : Finset Grid} {j k u U v V w W : ℕ}

def Hex (S : Finset Grid) (j k u v a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ 2*j=2*u+a+c ∧ 2*k=2*v+b+c ∧
  (u,v+b+c) ∈ S ∧ (u,v+c) ∈ S ∧ (u+c,v) ∈ S ∧
  (u+a+c,v) ∈ S ∧ (u+a+c,v+b) ∈ S ∧ (u+a,v+b+c) ∈ S

theorem corner (hm : Mirror S j k) (hs : S.card ≤ 7)
    (hu : u+U=2*j) (hv : v+V=2*k) (hw : w+W=2*j+2*k)
    (h1 : Twins S Prod.fst u) (h2 : Twins S Prod.snd v)
    (h3 : Twins S wt w)
    (bounds : ∀ x ∈ S, u ≤ x.1 ∧ x.1 ≤ U ∧ v ≤ x.2 ∧ x.2 ≤ V ∧ w ≤ wt x) :
    ∃ a b c, Hex S j k u v a b c := by
  obtain ⟨hw0,hw1,hw2⟩ := span_bounds h1 h2 h3 bounds
  have ofst : Opp S Prod.fst u U :=
    ⟨by omega,h1,flip hm h1 (by intro x y hx _;rw [hx,hu])⟩
  have osnd : Opp S Prod.snd v V :=
    ⟨by omega,h2,flip hm h2 (by intro x y _ hy;rw [hy,hv])⟩
  have osum : Opp S wt w W :=
    ⟨by omega,h3,flip hm h3 (by intro x y hx hy;unfold wt;omega)⟩
  have ca : (u,V) ∈ S := by
    obtain ⟨x,hx,hxl,hxr⟩ := meet hs ofst osnd (by
      intro x hx;obtain ⟨y,hy,hu',hv'⟩ := hm x hx
      exact ⟨y,hy,hu'.trans hu.symm,hv'.trans hv.symm⟩)
    have hw' := (bounds x hx).2.2.2.2
    unfold wt at hw'
    have ex : x = (u,V) := Prod.ext hxl (by simp;omega)
    rwa [←ex]
  have cb : (u,w-u) ∈ S := by
    obtain ⟨x,hx,hxl,hxr⟩ := meet hs ofst osum (by
      intro x hx;obtain ⟨y,hy,hu',hv'⟩ := hm x hx
      exact ⟨y,hy,hu'.trans hu.symm,by unfold wt;omega⟩)
    have hv' := (bounds x hx).2.2.2.1
    unfold wt at hxr
    have ex : x = (u,w-u) := Prod.ext hxl (by simp;omega)
    rwa [←ex]
  have cc : (w-v,v) ∈ S := by
    obtain ⟨x,hx,hxl,hxr⟩ := meet hs osnd osum (by
      intro x hx;obtain ⟨y,hy,hu',hv'⟩ := hm x hx
      exact ⟨y,hy,hv'.trans hv.symm,by unfold wt;omega⟩)
    have hu' := (bounds x hx).2.1
    unfold wt at hxr
    have ex : x = (w-v,v) := Prod.ext (by simp;omega) hxl
    rwa [←ex]
  obtain ⟨p,hp,hp1,hp2⟩ := hm _ ca
  obtain ⟨q,hq,hq1,hq2⟩ := hm _ cb
  obtain ⟨r,hr,hr1,hr2⟩ := hm _ cc
  let a := U+v-w
  let b := u+V-w
  let c := w-u-v
  dsimp at hp1 hp2 hq1 hq2 hr1 hr2
  refine ⟨a,b,c,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals dsimp only [a,b,c]
  all_goals try omega
  · rwa [show v+(u+V-w)+(w-u-v)=V by omega]
  · rwa [show v+(w-u-v)=w-u by omega]
  · rwa [show u+(w-u-v)=w-v by omega]
  · rwa [show (u+(U+v-w)+(w-u-v),v)=p by ext <;>simp <;>omega]
  · rwa [show (u+(U+v-w)+(w-u-v),v+(u+V-w))=q by ext <;>simp <;>omega]
  · rwa [show (u+(U+v-w),v+(u+V-w)+(w-u-v))=r by ext <;>simp <;>omega]

#print axioms corner
end Hexagon

/-!
# From supporting faces to the seven summands
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
namespace Hexagon

variable {S : Finset Grid} {j k u v a b c : ℕ}

theorem extract (hm : Mirror S j k) (hs : S.card ≤ 7) (hz : (j,k) ∈ S)
    (low1 : ∀ u, (∀ x ∈ S, u ≤ x.1) → (∃ x ∈ S, x.1=u) → Twins S Prod.fst u)
    (low2 : ∀ v, (∀ x ∈ S, v ≤ x.2) → (∃ x ∈ S, x.2=v) → Twins S Prod.snd v)
    (high : ∀ W, (∀ x ∈ S, wt x ≤ W) → (∃ x ∈ S, wt x=W) → Twins S wt W) :
    ∃ u v a b c, Hex S j k u v a b c := by
  have hn : S.Nonempty := ⟨_,hz⟩
  obtain ⟨x,hx,ex⟩ := Finset.exists_min_image S Prod.fst hn
  obtain ⟨y,hy,ey⟩ := Finset.exists_min_image S Prod.snd hn
  obtain ⟨z,hz,ez⟩ := Finset.exists_max_image S wt hn
  let u := x.1
  let v := y.2
  let W := wt z
  let U := 2*j-u
  let V := 2*k-v
  let w := 2*j+2*k-W
  have hu : u+U=2*j := by obtain ⟨x',_,h,_⟩ := hm x hx;unfold U u;omega
  have hv : v+V=2*k := by obtain ⟨y',_,_,h⟩ := hm y hy;unfold V v;omega
  have hw : w+W=2*j+2*k := by obtain ⟨z',_,h,g⟩ := hm z hz;unfold w W wt;omega
  have hw' := high W ez ⟨_,hz,rfl⟩
  have low3 : Twins S wt w := flip hm hw' (by intro i l hi hl;unfold wt;omega)
  refine ⟨u,v,corner hm hs hu hv hw (low1 u ex ⟨_,hx,rfl⟩) (low2 v ey ⟨_,hy,rfl⟩) low3 ?_⟩
  intro i hi
  obtain ⟨r,hr,hr1,hr2⟩ := hm i hi
  have h1 : u ≤ r.1 := ex _ hr
  have h2 : v ≤ r.2 := ey _ hr
  have h3 : wt r ≤ W := ez _ hr
  refine ⟨ex _ hi,by omega,ey _ hi,by omega,?_⟩
  unfold wt at h3 ⊢
  omega

def frame (j k u v a b c : ℕ) : Finset Grid :=
  {(u,v+b+c),(u,v+c),(u+c,v),(u+a+c,v),(u+a+c,v+b),(u+a,v+b+c),(j,k)}

theorem Hex.eq (h : Hex S j k u v a b c) (hz : (j,k) ∈ S) (hs : S.card ≤ 7) :
    S = frame j k u v a b c := by
  obtain ⟨ha,hb,hc,hj,hk,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  have hsub : frame j k u v a b c ⊆ S := by
    intro x hx
    simp only [frame,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have h7 : (frame j k u v a b c).card = 7 := by
    unfold frame
    rw [Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem,Finset.card_insert_of_notMem,Finset.card_singleton]
    all_goals (simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq];omega)
  exact (Finset.eq_of_subset_of_card_le hsub (hs.trans h7.ge)).symm

theorem Hex.sum {M : Type*} [AddCommMonoid M] (h : Hex S j k u v a b c)
    (hz : (j,k) ∈ S) (hs : S.card ≤ 7) (F : Grid → M) :
    ∑ z ∈ S, F z = F (u,v+b+c) + (F (u,v+c) + (F (u+c,v) + (F (u+a+c,v) +
      (F (u+a+c,v+b) + (F (u+a,v+b+c) + F (j,k)))))) := by
  rw [h.eq hz hs,frame]
  obtain ⟨ha,hb,hc,hj,hk,_⟩ := h
  rw [Finset.sum_insert,Finset.sum_insert,Finset.sum_insert,Finset.sum_insert,
      Finset.sum_insert,Finset.sum_insert,Finset.sum_singleton]
  all_goals (simp only [Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq];omega)

#print axioms extract
#print axioms Hex.eq
#print axioms Hex.sum
end Hexagon

/-!
# Endpoint coefficient formulas in arbitrary characteristic
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace Hexagon
open Polynomial

variable {K : Type*} [Field K]
def term (i j : ℕ) : K[X] := X^i*(X-1)^j
def tile (s : Grid) : K[X] := term (2*s.1) (2*s.2)

theorem term_coeff (i j n : ℕ) : (term i j : K[X]).coeff n =
    if i ≤ n then (-1:K)^(j-(n-i))*((j.choose (n-i):ℕ):K) else 0 := by
  rw [term,coeff_X_pow_mul',show (X-1 : K[X]) = X+C (-1) by simp [sub_eq_add_neg],coeff_X_add_C_pow]

theorem early {i j n : ℕ} (h : n < i) : (term i j : K[X]).coeff n = 0 := by
  rw [term_coeff,if_neg h.not_ge]

theorem late {i j n : ℕ} (h : i+j < n) : (term i j : K[X]).coeff n = 0 := by
  rw [term_coeff,if_pos (by omega),Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,mul_zero]

theorem first (i j : ℕ) : (term i (2*j) : K[X]).coeff i = 1 := by
  rw [term_coeff,if_pos le_rfl,Nat.sub_self,Nat.sub_zero,Nat.choose_zero_right,
      Nat.cast_one,Even.neg_one_pow (even_two_mul j),one_mul]

theorem second (i j : ℕ) : (term i (2*j) : K[X]).coeff (i+1) = -(2*(j:K)) := by
  rw [term_coeff,if_pos (by omega),show i+1-i=1 by omega,Nat.choose_one_right]
  rcases Nat.eq_zero_or_pos j with h|h
  · subst j;simp
  rw [Odd.neg_one_pow (show Odd (2*j-1) from ⟨j-1,by omega⟩)]
  push_cast;ring

theorem last (i j : ℕ) : (term i j : K[X]).coeff (i+j) = 1 := by
  rw [term_coeff,if_pos (by omega),Nat.add_sub_cancel_left,Nat.sub_self,
      pow_zero,Nat.choose_self,Nat.cast_one,one_mul]

theorem before_last (i j n : ℕ) (he : i+j=n+1) :
    (term i j : K[X]).coeff n = -(j:K) := by
  by_cases hj : j = 0
  · subst j;rw [early (by omega),Nat.cast_zero,neg_zero]
  rw [term_coeff,if_pos (by omega),show n-i=j-1 by omega,
    show j-(j-1)=1 by omega,Nat.choose_symm (by omega),Nat.choose_one_right,pow_one,neg_one_mul]

theorem switch (s : Grid) : (tile s : K[X]).comp (1-X) = tile s.swap := by
  simp only [tile,term,mul_comp,pow_comp,sub_comp,X_comp,one_comp,Prod.fst_swap,Prod.snd_swap]
  rw [show (1-X:K[X]) = -(X-1) by ring,show -(X-1)-1=(-X:K[X]) by ring,
      Even.neg_pow (even_two_mul _),Even.neg_pow (even_two_mul _),mul_comm]

theorem leading {s : Grid} {u : ℕ} (hm : u ≤ s.1) :
    (tile s : K[X]).coeff (2*u) = if s.1=u then 1 else 0 := by
  unfold tile
  split_ifs with hs
  · rw [hs,first]
  · exact early (by omega)

theorem trailing {s : Grid} {W : ℕ} (hm : wt s ≤ W) :
    (tile s : K[X]).coeff (2*W) = if wt s=W then 1 else 0 := by
  unfold tile
  unfold wt at *
  split_ifs with hs
  · rw [←hs,Nat.mul_add,last]
  · exact late (by omega)

#print axioms leading
#print axioms trailing
#print axioms before_last
end Hexagon
end

/-!
# A nonzero relation gives two points on each extreme face
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1400000

namespace Hexagon
open Polynomial

variable {K : Type*} [Field K] {S : Finset Grid} {q : Grid → K}

theorem twins_of_sum {f : Grid → ℕ} {m : ℕ} (hq : ∀ s ∈ S, q s ≠ 0)
    (hx : ∃ x ∈ S, f x=m)
    (hs : ∑ s ∈ S, q s*(if f s=m then 1 else 0) = 0) :
    Twins S f m := by
  obtain ⟨x,hx,he⟩ := hx
  by_contra hn
  rw [Finset.sum_eq_single_of_mem x hx] at hs
  · rw [if_pos he,mul_one] at hs
    exact hq x hx hs
  · intro y hy hne
    have hmy : f y ≠ m := fun h => hn ⟨y,hy,x,hx,hne,h,he⟩
    rw [if_neg hmy,mul_zero]

theorem low_first (hq : ∀ s ∈ S, q s ≠ 0)
    (hr : ∑ s ∈ S, C (q s) * tile s = 0) (u : ℕ)
    (hl : ∀ x ∈ S, u ≤ x.1) (hx : ∃ x ∈ S, x.1=u) :
    Twins S Prod.fst u := by
  apply twins_of_sum hq hx
  have h := congrArg (fun p : K[X] => p.coeff (2*u)) hr
  simp only [finsetSum_coeff,coeff_C_mul,coeff_zero] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun s hs => by rw [leading (hl s hs)]

theorem low_second (hq : ∀ s ∈ S, q s ≠ 0)
    (hr : ∑ s ∈ S, C (q s) * tile s = 0) (v : ℕ)
    (hl : ∀ x ∈ S, v ≤ x.2) (hx : ∃ x ∈ S, x.2=v) :
    Twins S Prod.snd v := by
  apply twins_of_sum hq hx
  have h := congrArg (fun p : K[X] => (p.comp (1-X)).coeff (2*v)) hr
  simp only [sum_comp,mul_comp,C_comp,switch,zero_comp,finsetSum_coeff,coeff_C_mul,coeff_zero] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun s hs => by rw [leading (s:=s.swap) (hl s hs)];rfl

theorem high_weight (hq : ∀ s ∈ S, q s ≠ 0)
    (hr : ∑ s ∈ S, C (q s) * tile s = 0) (W : ℕ)
    (hl : ∀ x ∈ S, wt x ≤ W) (hx : ∃ x ∈ S, wt x=W) :
    Twins S wt W := by
  apply twins_of_sum hq hx
  have h := congrArg (fun p : K[X] => p.coeff (2*W)) hr
  simp only [finsetSum_coeff,coeff_C_mul,coeff_zero] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun s hs => by rw [trailing (hl s hs)]

theorem relation_shape {j k : ℕ} (hm : Mirror S j k) (hs : S.card ≤ 7) (hz : (j,k) ∈ S)
    (hq : ∀ s ∈ S, q s ≠ 0)
    (hr : ∑ s ∈ S, C (q s) * tile s = 0) :
    ∃ u v a b c, Hex S j k u v a b c :=
  extract hm hs hz (low_first hq hr) (low_second hq hr) (high_weight hq hr)

#print axioms low_first
#print axioms low_second
#print axioms high_weight
#print axioms relation_shape
end Hexagon

/-!
# A relation on a hexagon forces all three side lengths to vanish in K

Translations have been removed. The seven terms have exponents
(0,2(b+c)), (0,2c), (2c,0), (2(a+c),0), (2(a+c),2b),
(2a,2(b+c)), (a+c,b+c). The first and last two coefficients
read the three sides. There is no characteristic-zero hypothesis.
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace Hexagon
open Polynomial
variable {K : Type*} [Field K]

def chain (a b c : ℕ) (p q r s t u g : K) : K[X] :=
  C p * term 0 (2*(b+c)) + C q * term 0 (2*c) + C r * term (2*c) 0 +
  C s * term (2*(a+c)) 0 + C t * term (2*(a+c)) (2*b) +
  C u * term (2*a) (2*(b+c)) + C g * term (a+c) (b+c)

variable {a b c : ℕ} {p q r s t u g : K}

theorem zero_gap (h2 : (2:K) ≠ 0) (hp : p ≠ 0) {l m : ℕ}
    (h0 : p+q=0) (h1 : p*(-(2*((l+m:ℕ):K))) + q*(-(2*(m:K))) = 0) :
    (l:K) = 0 := by
  rw [Nat.cast_add] at h1
  apply (mul_eq_zero.mp (show 2*p*(l:K)=0 by linear_combination -h1 - 2*(m:K)*h0)).resolve_left
  exact mul_ne_zero h2 hp

theorem left_length (h2 : (2:K) ≠ 0) (ha : 0 < a) (hc : 0 < c)
    (hp : p ≠ 0) (hr : chain a b c p q r s t u g = 0) : (b:K) = 0 := by
  have h0 := congrArg (fun P : K[X] => P.coeff 0) hr
  have h1 := congrArg (fun P : K[X] => P.coeff 1) hr
  simp only [chain,coeff_add,coeff_C_mul,coeff_zero] at h0 h1
  rw [first,first,early (by omega),early (by omega),early (by omega),
    early (by omega),early (by omega)] at h0
  rw [second 0 (b+c),second 0 c,early (by omega),early (by omega),early (by omega),
    early (by omega),early (by omega)] at h1
  simp only [mul_one,mul_zero,add_zero] at h0 h1
  exact zero_gap h2 hp h0 h1

theorem flip_term (i j : ℕ) : (term i j : K[X]).comp (1-X) =
    C ((-1:K)^(i+j)) * term j i := by
  simp only [term,mul_comp,pow_comp,sub_comp,X_comp,one_comp,C_pow,map_neg,map_one]
  rw [show (1-X:K[X]) = -(X-1) by ring,show -(X-1)-1=(-X:K[X]) by ring]
  rw [neg_pow,neg_pow,pow_add];ring

theorem flip_even (i j : ℕ) : (term (2*i) (2*j) : K[X]).comp (1-X) =
    term (2*j) (2*i) := switch (i,j)

theorem chain_swap (a b c : ℕ) (p q r s t u g : K) :
    (chain a b c p q r s t u g).comp (1-X) =
    chain b a c s r q p u t (g*(-1)^(a+c+(b+c))) := by
  simp only [chain,add_comp,mul_comp,C_comp]
  rw [flip_even 0 (b+c),flip_even 0 c,flip_even c 0,flip_even (a+c) 0,
    flip_even (a+c) b,flip_even a (b+c),flip_term,C_mul]
  ring

theorem bottom_length (h2 : (2:K) ≠ 0) (hb : 0 < b) (hc : 0 < c)
    (hs : s ≠ 0) (hr : chain a b c p q r s t u g = 0) : (a:K) = 0 := by
  have h := chain_swap a b c p q r s t u g
  rw [hr,zero_comp] at h
  exact left_length h2 hb hc hs h.symm

theorem top_length (h2 : (2:K) ≠ 0) (ha : 0 < a) (hb : 0 < b)
    (hu : u ≠ 0) (hr : chain a b c p q r s t u g = 0) : (c:K) = 0 := by
  let d := 2*(a+b+c)
  let n := d-1
  have ht : 2*(a+c)+2*b = d := by unfold d;omega
  have hu' : 2*a+2*(b+c) = d := by unfold d;omega
  have hn : n+1 = d := by unfold n d;omega
  have h0 := congrArg (fun P : K[X] => P.coeff d) hr
  have h1 := congrArg (fun P : K[X] => P.coeff n) hr
  simp only [chain,coeff_add,coeff_C_mul,coeff_zero] at h0 h1
  have top {i j : ℕ} (he : i+j=d) : (term i j : K[X]).coeff d = 1 := by
    rw [←he,last]
  rw [late (by omega),late (by omega),late (by omega),late (by omega),
    top ht,top hu',late (by omega)] at h0
  rw [late (by omega),late (by omega),late (by omega),late (by omega),
    before_last _ _ _ (ht.trans hn.symm),before_last _ _ _ (hu'.trans hn.symm),
    late (by omega)] at h1
  simp only [mul_one,mul_zero,add_zero,zero_add,Nat.cast_mul,Nat.cast_ofNat] at h0 h1
  apply zero_gap (p:=u) (q:=t) (m:=b) h2 hu
  · rw [add_comm];exact h0
  · rw [add_comm,show c+b=b+c by omega];exact h1

#print axioms left_length
#print axioms bottom_length
#print axioms top_length
end Hexagon
end

/-!
# Prime-characteristic descent

The substitution X ↦ Xᵖ fixes coefficients. No perfection assumption on
the field, nor any extraction of p-th roots of coefficients, is needed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

namespace Hexagon
open Polynomial

variable {K : Type*} [Field K]

theorem expand_term {d : ℕ} [Fact d.Prime] [CharP K d] (i j : ℕ) :
    expand K d (term i j) = term (d*i) (d*j) := by
  have hx : expand K d (X-1) = (X-1)^d := by
    rw [map_sub,expand_X,map_one,sub_pow_char,one_pow]
  rw [term,term,map_mul,map_pow,map_pow,hx,expand_X,pow_mul,pow_mul]

theorem expand_chain {d : ℕ} [Fact d.Prime] [CharP K d] (a b c : ℕ) (p q r s t u g : K) :
    expand K d (chain a b c p q r s t u g) = chain (d*a) (d*b) (d*c) p q r s t u g := by
  simp only [chain,map_add,map_mul,expand_C,expand_term,Nat.mul_zero,
    show ∀ k, d*(2*k)=2*(d*k) from fun k => by ring,Nat.mul_add]

theorem chain_ne_zero (h2 : (2:K) ≠ 0) {a b c : ℕ} {p q r s t u g : K}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : p ≠ 0) (hs : s ≠ 0) (hu : u ≠ 0) :
    chain a b c p q r s t u g ≠ 0 := by
  induction a using Nat.strong_induction_on generalizing b c with
  | h a ih =>
    intro he
    have hA := bottom_length h2 hb hc hs he
    have hB := left_length h2 ha hc hp he
    have hC := top_length h2 ha hb hu he
    let d := ringChar K
    obtain ⟨i,hi⟩ := (CharP.cast_eq_zero_iff K d a).mp hA
    obtain ⟨j,hj⟩ := (CharP.cast_eq_zero_iff K d b).mp hB
    obtain ⟨k,hk⟩ := (CharP.cast_eq_zero_iff K d c).mp hC
    have hd : d ≠ 0 := fun hz => ha.ne' (by rw [hi,hz,zero_mul])
    have hpr := CharP.char_prime_of_ne_zero K hd
    let _ : Fact d.Prime := ⟨hpr⟩
    have hpos {m n : ℕ} (hm : 0 < m) (he : m=d*n) : 0 < n :=
      Nat.pos_of_ne_zero (fun h => hm.ne' (by rw [he,h,mul_zero]))
    have hi' := hpos ha hi
    have hlt : i < a := by
      rw [hi];exact (show i=1*i from (one_mul _).symm).trans_lt
        (Nat.mul_lt_mul_of_pos_right hpr.one_lt hi')
    apply ih i hlt hi' (hpos hb hj) (hpos hc hk)
    apply (expand_eq_zero hpr.pos).mp
    rw [expand_chain,←hi,←hj,←hk]
    exact he

#print axioms expand_chain
#print axioms chain_ne_zero
end Hexagon

/-!
# A sparse-support independence theorem

No centrally symmetric support of at most seven lattice points containing
its center can support a relation among X²ⁱ(X−1)²ʲ in characteristic ≠ 2.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000

namespace Hexagon
open Polynomial

variable {K : Type*} [Field K]

theorem coefficient_factor {i j u v l m : ℕ}
    (hi : 2*i = 2*u+l) (hj : 2*j=2*v+m) :
    (tile (i,j) : K[X]) = tile (u,v)*term l m := by
  simp only [tile,term,hi,hj,pow_add]
  ring

theorem tile_ne_zero (s : Grid) : (tile s : K[X]) ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (by simpa using (X_sub_C_ne_zero (1:K))))

theorem sparse (h2 : (2:K) ≠ 0) {S : Finset Grid} {j k : ℕ}
    (hm : Mirror S j k) (hs : S.card ≤ 7) (hz : (j,k) ∈ S)
    {q : Grid → K} (hq : ∀ s ∈ S, q s ≠ 0) :
    ∑ s ∈ S, C (q s) * tile s ≠ 0 := by
  intro hr
  obtain ⟨u,v,a,b,c,h⟩ := relation_shape hm hs hz hq hr
  rw [h.sum hz hs] at hr
  obtain ⟨ha,hb,hc,hj,hk,h1,h2',h3,h4,h5,h6⟩ := h
  have hne := chain_ne_zero (q:=q (u,v+c)) (r:=q (u+c,v))
    (t:=q (u+a+c,v+b)) (g:=q (j,k)) h2 ha hb hc (hq _ h1) (hq _ h4) (hq _ h6)
  apply mul_ne_zero (tile_ne_zero (K:=K) (u,v)) hne
  have hf {i j l m : ℕ} (hi : 2*i=2*u+l) (hj : 2*j=2*v+m) :
      (tile (i,j) : K[X]) = tile (u,v)*term l m := coefficient_factor hi hj
  rw [hf (i:=u) (j:=v+b+c) (l:=0) (m:=2*(b+c)) (by omega) (by omega),
      hf (i:=u) (j:=v+c) (l:=0) (m:=2*c) (by omega) (by omega),
      hf (i:=u+c) (j:=v) (l:=2*c) (m:=0) (by omega) (by omega),
      hf (i:=u+a+c) (j:=v) (l:=2*(a+c)) (m:=0) (by omega) (by omega),
      hf (i:=u+a+c) (j:=v+b) (l:=2*(a+c)) (m:=2*b) (by omega) (by omega),
      hf (i:=u+a) (j:=v+b+c) (l:=2*a) (m:=2*(b+c)) (by omega) (by omega),
      hf (i:=j) (j:=k) (l:=a+c) (m:=b+c) (by omega) (by omega)] at hr
  unfold chain
  linear_combination hr

theorem no_thin {S : Finset Grid} {x y z : Grid} {f : Grid → ℕ}
    (hz : z ∈ S) (hsub : S ⊆ {x,y,z}) (hxy : f x ≠ f y)
    (hxz : f x ≠ f z) (hyz : f y ≠ f z)
    (ht : ∀ m, (∀ t ∈ S, m ≤ f t) → (∃ t ∈ S, f t = m) → Twins S f m) : False := by
  obtain ⟨t,ht',eh⟩ := Finset.exists_min_image S f ⟨z,hz⟩
  obtain ⟨u,hu,v,hv,hne,eu,ev⟩ := ht _ eh ⟨t,ht',rfl⟩
  have e := eu.trans ev.symm
  have e1 := hsub hu
  have e2 := hsub hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at e1 e2
  rcases e1 with e1|e1|e1 <;> rcases e2 with e2|e2|e2 <;> subst u v
  all_goals first | exact hne rfl | omega

#print axioms sparse
#print axioms no_thin
end Hexagon
