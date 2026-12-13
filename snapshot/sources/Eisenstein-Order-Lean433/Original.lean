import Eisenstein
import LeanPlayground.PerfectCuboid.LatticeBox

/-!
# Exact upstream compatibility

The imported declaration family_identity certifies the two natural-number
identities, with exactly the signs used in the denominators below. We prove
the order statement for this point, using the usual group on the smooth
Weierstrass model and [1:1:1:0] as origin. No assumption on the third face.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1800000
namespace Eis.Upstream
open PerfectCuboid.Lattice

def rootB (b c : ℕ) := b*(27*b^6+162*b^5*c+673*b^4*c^2+1164*b^3*c^3+
                       1197*b^2*c^4+690*b*c^5+183*c^6)
def rootC (b c : ℕ) := c*(183*b^6+690*b^5*c+1197*b^4*c^2+1164*b^3*c^3+
                       673*b^2*c^4+162*b*c^5+27*c^6)

theorem castA (b c : ℕ) : (famA b c : ℚ) = A (b:ℚ) c := by unfold famA A;push_cast;rfl
theorem castD {b c : ℕ} (h : c ≤ b) : (famD b c : ℚ) = D (b:ℚ) c := by
  unfold famD D T
  push_cast [Nat.cast_sub h]
  rfl
theorem castB (b c : ℕ) : (rootB b c : ℚ) = R (b:ℚ) c := by unfold rootB R;push_cast;rfl
theorem castC (b c : ℕ) : (rootC b c : ℚ) = S (b:ℚ) c := by unfold rootC S;push_cast;rfl

theorem original_root_identities {b c : ℕ} (h : c ≤ b) :
    famA b c^2+famA b c*(b*famD b c)+(b*famD b c)^2 = rootB b c^2 ∧
    famA b c^2+famA b c*(c*famD b c)+(c*famD b c)^2 = rootC b c^2 :=
  PerfectCuboid.Lattice.family_identity b c (b-c) (by omega)

theorem original_homogeneous {b c : ℕ} (h : c ≤ b) :
    HomQuad (b:ℚ) c (famA b c) (rootB b c) (rootC b c) (famD b c) := by
  obtain ⟨h1,h2⟩ := original_root_identities h
  exact ⟨by exact_mod_cast h1.symm,by exact_mod_cast h2.symm⟩

theorem family_point {b c : ℕ} (hc : 0 < c) (h : c < b) :
    0 < famD b c ∧ 0 < rootB b c ∧ 0 < rootC b c ∧
    InfiniteAt (b:ℚ) c ((famA b c:ℚ)/famD b c) ((rootB b c:ℚ)/famD b c)
                       ((rootC b c:ℚ)/famD b c) := by
  have hb : 0 < b := hc.trans h
  have hd : 0 < b-c := by omega
  have hd' : 0 < famD b c := by unfold famD; positivity
  refine ⟨hd',by unfold rootB;positivity,by unfold rootC;positivity,?_,?_⟩
  · exact normalization (by exact_mod_cast hd'.ne') (original_homogeneous h.le)
  · rw [castA,castD h.le,castB,castC]
    exact (rational_family (by exact_mod_cast hb : (0:ℚ)<b)
      (by exact_mod_cast hc : (0:ℚ)<c) (by exact_mod_cast h.ne')).2

#print axioms PerfectCuboid.Lattice.family_identity
#print axioms original_homogeneous
#print axioms family_point
end Eis.Upstream

/-!
# The actual upstream natural family, on the normalized quartic itself
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
namespace Eis.Upstream
open PerfectCuboid.Lattice

variable {b c : ℕ}

theorem nice_cast (hc : 0 < c) (h : c < b) : Nice (b:ℚ) c :=
  rational_nice (by exact_mod_cast hc.trans h) (by exact_mod_cast hc) (by exact_mod_cast h.ne')

def originalPoint (hc : 0 < c) (h : c < b) : C (nice_cast hc h).toGood :=
  .affine ((famA b c : ℚ)/famD b c) ((rootB b c : ℚ)/famD b c)
          ((rootC b c : ℚ)/famD b c)
          (normalization (by exact_mod_cast (family_point hc h).1.ne') (original_homogeneous h.le))

theorem point_identity (hc : 0 < c) (h : c < b) :
    originalPoint hc h = familyPoint (nice_cast hc h) := by
  apply reps_injective
  change ((famA b c : ℚ)/famD b c,(rootB b c : ℚ)/famD b c,(rootC b c : ℚ)/famD b c,(1:ℚ)) =
    (fa (b:ℚ) c,fr (b:ℚ) c,fs (b:ℚ) c,(1:ℚ))
  rw [castA,castD h.le,castB,castC];rfl

theorem exact_projective_order (hc : 0 < c) (h : c < b) (n : ℕ) (hn : 0 < n) :
    n • originalPoint hc h ≠ 0 := by
  rw [point_identity]
  exact rational_projective_order (by exact_mod_cast hc.trans h)
    (by exact_mod_cast hc) (by exact_mod_cast h.ne') n hn

theorem every_obvious_origin (hc : 0 < c) (h : c < b)
    (p : C (nice_cast hc h).toGood) (hp : Obvious p) (n : ℕ) (hn : 0 < n) :
    n • (originalPoint hc h - p) ≠ 0 := by
  rw [point_identity]
  have hn' := rational_base (by exact_mod_cast hc.trans h : (0:ℚ)<b)
    (by exact_mod_cast hc : (0:ℚ)<c) (by exact_mod_cast h.ne')
  exact projective_relative (nice_cast hc h) hn' (nice_cast hc h).family p hp n hn

#print axioms point_identity
#print axioms exact_projective_order
#print axioms every_obvious_origin
end Eis.Upstream

/-!
# Infinitely many pairwise non-proportional upstream Eisenstein bricks
-/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1500000

namespace Eis.Upstream
open PerfectCuboid.Lattice

theorem clear_positive {q : ℚ} (hq : 0 < q) {t : ℕ} (ht : q.den ∣ t) :
    ∃ n : ℕ, (n:ℚ) = q*t := by
  obtain ⟨k,rfl⟩ := ht
  refine ⟨q.num.natAbs*k,?_⟩
  have h1 : (q.num.natAbs:ℚ) = q.num := by
    rw [← Int.cast_natCast,Int.natAbs_of_nonneg (Rat.num_pos.mpr hq).le]
  have h2 : (q.num:ℚ) = q*q.den :=
    (div_eq_iff (by exact_mod_cast q.den_ne_zero : (q.den:ℚ) ≠ 0)).mp (Rat.num_div_den q)
  rw [Nat.cast_mul,Nat.cast_mul,h1,h2,mul_assoc]

theorem clear_face {b t x u : ℕ} {a r : ℚ}
    (hx : (x:ℚ) = a*t) (hu : (u:ℚ) = r*t)
    (hr : r^2 = a^2+a*(b:ℚ)+(b:ℚ)^2) : IsSquare (x^2+x*(b*t)+(b*t)^2) := by
  refine ⟨u,?_⟩
  have he : (x:ℚ)^2+(x:ℚ)*((b:ℚ)*t)+((b:ℚ)*t)^2 = (u:ℚ)*u := by
    rw [hx,hu,←sq,mul_pow r,hr];ring
  exact_mod_cast he

theorem unbounded_bricks {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (hne : b ≠ c)
    (hbc : IsSquare (b^2+b*c+c^2)) (M : ℚ) :
    ∃ x t : ℕ, 0 < t ∧ M < (x:ℚ)/t ∧ IsEisensteinBrick x (b*t) (c*t) := by
  obtain ⟨a,r,s,ha,ha',hr,hs,hq⟩ := arbitrarily_large_edge
    (by exact_mod_cast hb : (0:ℚ)<b) (by exact_mod_cast hc : (0:ℚ)<c)
    (by exact_mod_cast hne) M
  let t := a.den*r.den*s.den
  have ht : 0 < t := Nat.mul_pos (Nat.mul_pos a.den_pos r.den_pos) s.den_pos
  have ht' : (0:ℚ) < t := by exact_mod_cast ht
  obtain ⟨x,hx⟩ := clear_positive ha' (t:=t) (by unfold t;rw [mul_assoc];exact dvd_mul_right _ _)
  obtain ⟨u,hu⟩ := clear_positive hr (t:=t) (by unfold t;rw [mul_comm a.den,mul_assoc];exact dvd_mul_right _ _)
  obtain ⟨v,hv⟩ := clear_positive hs (t:=t) (by unfold t;exact dvd_mul_left _ _)
  have hx' : (0:ℚ) < x := by rw [hx];exact mul_pos ha' ht'
  refine ⟨x,t,ht,by rw [hx,mul_div_cancel_right₀ _ ht'.ne'];exact ha,
    by exact_mod_cast hx',Nat.mul_pos hb ht,Nat.mul_pos hc ht,
    clear_face hx hu hq.1,clear_face hx hv hq.2,?_⟩
  obtain ⟨d,hd⟩ := hbc
  refine ⟨d*t,?_⟩
  calc
    _ = (b^2+b*c+c^2)*t^2 := by ring
    _ = _ := by rw [hd];ring

theorem infinitely_many_shapes {b c : ℕ} (hb : 0 < b) (hc : 0 < c) (hne : b ≠ c)
    (hbc : IsSquare (b^2+b*c+c^2)) :
    Set.Infinite {q : ℚ | ∃ x t : ℕ, 0 < t ∧ q = (x:ℚ)/t ∧ IsEisensteinBrick x (b*t) (c*t)} := by
  intro hfin
  obtain ⟨M,hM⟩ := hfin.bddAbove
  obtain ⟨x,t,ht,hx,h⟩ := unbounded_bricks hb hc hne hbc M
  exact hx.not_ge (hM (show (x:ℚ)/t ∈ {q : ℚ | ∃ y d : ℕ, 0 < d ∧ q = (y:ℚ)/d ∧
    IsEisensteinBrick y (b*d) (c*d)} from ⟨x,t,ht,rfl,h⟩))

theorem five_three :
    Set.Infinite {q : ℚ | ∃ x t : ℕ, 0 < t ∧ q = (x:ℚ)/t ∧ IsEisensteinBrick x (5*t) (3*t)} :=
  infinitely_many_shapes (by decide) (by decide) (by decide) ⟨7,by decide⟩

#print axioms unbounded_bricks
#print axioms infinitely_many_shapes
#print axioms five_three
end Eis.Upstream
