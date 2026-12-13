import ConcreteBrick

/-! The exceptional window has no possible cofactor below 14396.
The finite list is computed by the kernel, not by native evaluation. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 8500000
set_option maxRecDepth 24000
namespace PowerBound
namespace Early
variable {m p : ℕ}

def short (m : ℕ) : Prop :=
  m=6079 ∨ m=6656 ∨ m=7472 ∨ m=8049 ∨ m=9681 ∨ m=9780 ∨ m=11074 ∨ m=11412 ∨ m=11651 ∨ m=12228 ∨ m=12665 ∨ m=13143 ∨ m=13720 ∨ m=13819 ∨ m=14297
instance (m : ℕ) : Decidable (short m) := by unfold short;infer_instance

theorem rejected (e : Exception p m) (h : short m) : False := by
  unfold short at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have h := e.balanced 6079 (Nat.prime_def_minFac.mpr ⟨by decide,by decide +kernel⟩) (by decide)
    exact (by decide : ¬(6079:ℕ)^2≤6079) h
  · have h := e.advanced 2 9 (by decide) (by decide) (by decide)
    exact (by decide : ¬((2:ℕ)^9)^26≤4096*6656^14) h
  · have h := e.balanced 467 (Nat.prime_def_minFac.mpr ⟨by decide,by decide +kernel⟩) (by decide)
    exact (by decide : ¬(467:ℕ)^2≤7472) h
  · have h := e.balanced 2683 (Nat.prime_def_minFac.mpr ⟨by decide,by decide +kernel⟩) (by decide)
    exact (by decide : ¬(2683:ℕ)^2≤8049) h
  · have h := e.balanced 461 (Nat.prime_def_minFac.mpr ⟨by decide,by decide +kernel⟩) (by decide)
    exact (by decide : ¬(461:ℕ)^2≤9681) h
  · have h := e.balanced 163 (Nat.prime_def_minFac.mpr ⟨by decide,by decide +kernel⟩) (by decide)
    exact (by decide : ¬(163:ℕ)^2≤9780) h
  · have h := e.balanced 113 (Nat.prime_def_minFac.mpr ⟨by decide,by decide +kernel⟩) (by decide)
    exact (by decide : ¬(113:ℕ)^2≤11074) h
  · have h := e.balanced 317 (Nat.prime_def_minFac.mpr ⟨by decide,by decide +kernel⟩) (by decide)
    exact (by decide : ¬(317:ℕ)^2≤11412) h
  · have h := e.balanced 191 (Nat.prime_def_minFac.mpr ⟨by decide,by decide +kernel⟩) (by decide)
    exact (by decide : ¬(191:ℕ)^2≤11651) h
  · have h := e.balanced 1019 (Nat.prime_def_minFac.mpr ⟨by decide,by decide +kernel⟩) (by decide)
    exact (by decide : ¬(1019:ℕ)^2≤12228) h
  · have h := e.balanced 149 (Nat.prime_def_minFac.mpr ⟨by decide,by decide +kernel⟩) (by decide)
    exact (by decide : ¬(149:ℕ)^2≤12665) h
  · have h := e.balanced 337 (Nat.prime_def_minFac.mpr ⟨by decide,by decide +kernel⟩) (by decide)
    exact (by decide : ¬(337:ℕ)^2≤13143) h
  · have h := e.advanced 7 3 (by decide) (by decide) (by decide)
    exact (by decide : ¬((7:ℕ)^3)^26≤4096*13720^14) h
  · have h := e.balanced 1063 (Nat.prime_def_minFac.mpr ⟨by decide,by decide +kernel⟩) (by decide)
    exact (by decide : ¬(1063:ℕ)^2≤13819) h
  · have h := e.advanced 29 2 (by decide) (by decide) (by decide)
    exact (by decide : ¬((29:ℕ)^2)^26≤4096*14297^14) h

def top (m : ℕ) := 1414214*m/1000000

theorem ceiling (e : Exception p m) (hi : m<14396) : top m=p ∧ 1393*m≤985*p+17 ∧ 985*p+17<1393*m+29 := by
  have b := e.improved
  have c := e.below
  have f := Nat.sub_add_cancel c.le
  have h : 1414212*m<1000000*p := by
    by_contra! a
    nlinarith only [Nat.pow_le_pow_left a 2,b.2.2,f,Nat.zero_le (m^2)]
  have g : 1000000*p≤1414214*m := by
    by_contra! a
    nlinarith only [Nat.pow_lt_pow_left a (show 2 ≠ 0 by decide),c,Nat.zero_le (m^2)]
  refine ⟨?_,by omega,by omega⟩
  unfold top
  apply Nat.div_eq_of_lt_le
  · omega
  omega

def check (m : ℕ) : Bool :=
  let p := top m
  if m<14396 ∧ p^2<2*m^2 ∧ 512^2*(2*m^2-p^2)<m^2 ∧ p.minFac=p then decide (short m)
  else true


def candidate (i j : ℕ) := (408*(i+968))%985 + 985*j
def row (i : ℕ) := (List.range 15).all fun j => check (candidate i j)

theorem bound : (List.range 29).all row = true := by decide +kernel

theorem threshold (e : Exception p m) (hp : p.Prime) : 14396≤m := by
  by_contra! h
  obtain ⟨w,l,r⟩ := ceiling e h
  let x := 985*p+17-1393*m
  have hx : x<29 := by unfold x;omega
  have t : 408*(x+968)+985*(577*m)=m+985*(408*(p+1)) := by
    unfold x;omega
  have t' := congrArg (fun a : ℕ => a%985) t
  change (408*(x+968)+985*(577*m))%985=(m+985*(408*(p+1)))%985 at t'
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at t'
  have ht : candidate x (m/985) = m := by
    unfold candidate
    rw [t',Nat.mod_add_div]
  have ok : row x=true := List.all_eq_true.mp bound x (List.mem_range.mpr hx)
  have f : check (candidate x (m/985))=true := List.all_eq_true.mp ok (m/985) (List.mem_range.mpr (by omega))
  rw [ht] at f
  simp only [check,w,h,e.below,e.improved.2.2,(Nat.prime_def_minFac.mp hp).2,and_self,if_true,decide_eq_true_eq] at f
  exact rejected e f

theorem large (e : Exception p m) (hp : p.Prime) : 293088164≤p*m := by
  have a := threshold e hp
  have h : 20359≤p := by
    rw [e.floor]
    exact (by decide +kernel : 20359≤Nat.sqrt (2*14396^2)).trans
      (Nat.sqrt_le_sqrt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left a 2)))
  exact Nat.mul_le_mul h a

#print axioms threshold
#print axioms large
end Early
end PowerBound

namespace EulerBrick
variable {a b c : ℕ+} {p m : ℕ}

theorem IsPerfectCuboid.no_early_exception (h : IsPerfectCuboid a b c)
    (hprim : Primitive a b c) (u : ℕ+) (hu : u=a ∨ u=b ∨ u=c)
    (hp : p.Prime) (ha : normalizedEdge u=p*m) (hm : m<p) :
    14396≤m ∧ 293088164≤normalizedEdge u := by
  have e := (h.all_edge_prime_alternative hprim u hu hp ha).resolve_left (not_le.mpr hm)
  rw [ha]
  exact ⟨PowerBound.Early.threshold e hp,PowerBound.Early.large e hp⟩
end EulerBrick
#print axioms EulerBrick.IsPerfectCuboid.no_early_exception
