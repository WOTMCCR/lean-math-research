module
public import OrderedCounts
@[expose] public section

/-! The marked count at each sensor lies strictly between consecutive triangular
numbers and avoids their successors. This separates it from the low satellite
blocks; all large blocks and core vertices have still higher counts. -/
noncomputable section
open Finset SimpleGraph
namespace TriangleSpectrum.Layout
variable (L : Layout)

lemma block_clique (B : L.Block) : L.G.IsClique (L.members B) := by
  intro x hx y hy hne
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  exact (L.adj_sat_sat _ _).mpr ⟨rfl, fun e => hne (congrArg L.sat e)⟩

lemma in_block {B : L.Block} {z : L.V} (hz : z ∈ L.members B) :
    ∃ x : L.Sat, x.1 = B ∧ z = L.sat x := by
  obtain ⟨u,_,rfl⟩ := mem_image.mp hz
  exact ⟨⟨B,u⟩,rfl,rfl⟩

lemma sees_sensor {i : L.I} {z : L.V} (h : z ∈ L.G.neighborFinset (L.sensor i)) :
    ∃ x : L.Sat, x.1.1 = i ∧ z = L.sat x := by
  rw [mem_neighborFinset] at h
  rcases z with j | x | k
  · exact (L.adj_sensor_sensor i j h).elim
  · exact ⟨x,h,rfl⟩
  · exact (L.adj_sensor_core i k h).elim

lemma sensor_count (i : L.I) :
    L.τ (L.sensor i) = (L.a i).choose 2 + L.b i := by
  classical
  let P := fun j : Option (Fin (L.b i)) => pairs L.G (L.members ⟨i,j⟩)
  have hd : (↑(univ : Finset (Option (Fin (L.b i)))) : Set (Option (Fin (L.b i)))).PairwiseDisjoint P := by
    intro j _ k _ hjk
    apply Finset.disjoint_left.mpr
    intro A hj hk
    obtain ⟨v,hv,_,_,_,he⟩ := pairs_cases L.G hj
    have hvA : v ∈ A := by rw [he]; simp
    have hv' := ((mem_pairs L.G).mp hk).1 hvA
    obtain ⟨x,hx,rfl⟩ := L.in_block hv
    have heq : (⟨i,j⟩ : L.Block) = ⟨i,k⟩ := hx.symm.trans ((L.sat_in_members _ _).mp hv')
    exact hjk (by simpa using heq)
  have he : pairs L.G (L.G.neighborFinset (L.sensor i)) = univ.biUnion P := by
    apply Finset.ext
    intro A
    constructor
    · intro ha
      obtain ⟨v,hv,w,hw,had,rfl⟩ := pairs_cases L.G ha
      obtain ⟨x,hx,rfl⟩ := L.sees_sensor hv
      obtain ⟨y,_,rfl⟩ := L.sees_sensor hw
      obtain ⟨B,u⟩ := x
      obtain ⟨i',j⟩ := B
      change i' = i at hx
      subst i'
      apply mem_biUnion.mpr
      refine ⟨j,mem_univ _,(pair_mem L.G).mpr ⟨?_,?_,had⟩⟩
      · exact (L.sat_in_members _ _).mpr rfl
      · exact (L.sat_in_members _ _).mpr ((L.adj_sat_sat _ _).mp had).1.symm
    · intro ha
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp ha
      obtain ⟨hsub,hcard,hcl⟩ := (mem_pairs L.G).mp hj
      apply (mem_pairs L.G).mpr
      refine ⟨?_,hcard,hcl⟩
      intro z hz
      obtain ⟨x,hx,rfl⟩ := L.in_block (hsub hz)
      rw [mem_neighborFinset,adj_sensor_sat,hx]
  unfold τ
  rw [triangle_pairs,he,card_biUnion hd]
  have hc (j : Option (Fin (L.b i))) :
      (P j).card = (L.size ⟨i,j⟩).choose 2 := by
    unfold P
    rw [pairs_clique L.G _ (L.block_clique _),card_members]
  simp_rw [hc]
  rw [Fintype.sum_option]
  simp [size_none,size_some]

lemma sensor_gap (i : L.I) :
    (L.a i).choose 2 + 1 < L.τ (L.sensor i) ∧
      L.τ (L.sensor i) < (L.a i+1).choose 2 := by
  have := L.bmin i
  have := L.small i
  rw [sensor_count,Nat.choose_succ_succ' _ 1,Nat.choose_one_right]
  change _ ∧ _ < L.a i + (L.a i).choose 2
  omega

lemma sensor_dichotomy (i : L.I) (u : ℕ) :
    L.τ (L.sensor i) < u.choose 2 ∨ u.choose 2 + 1 < L.τ (L.sensor i) := by
  rcases le_or_gt u (L.a i) with h | h
  · exact Or.inr ((Nat.add_le_add_right (Nat.choose_le_choose 2 h) 1).trans_lt
      (L.sensor_gap i).1)
  · exact Or.inl ((L.sensor_gap i).2.trans_le (Nat.choose_le_choose 2 h))

lemma sensor_inj : Function.Injective (fun i => L.τ (L.sensor i)) := by
  intro i j h
  change L.τ (L.sensor i) = L.τ (L.sensor j) at h
  have hlt (u v : L.I) (huv : L.a u < L.a v) : L.τ (L.sensor u) < L.τ (L.sensor v) := by
    have hl := (L.sensor_gap u).2.trans_le (Nat.choose_le_choose 2 huv)
    have := (L.sensor_gap v).1
    omega
  have he : L.a i = L.a j := by
    rcases lt_trichotomy (L.a i) (L.a j) with hp | hp | hp
    · exact ((hlt _ _ hp).ne h).elim
    · exact hp
    · exact ((hlt _ _ hp).ne h.symm).elim
  apply L.unique _ _ he
  rw [sensor_count,sensor_count,he] at h
  exact Nat.add_left_cancel h

lemma sensor_core_lt (i : L.I) (j : L.Core) :
    L.τ (L.sensor i) < L.τ (L.core j) := by
  have hm : L.a i < L.M := lt_of_le_of_lt (L.fits i) L.mass_lower
  exact (L.sensor_gap i).2.trans_le ((Nat.choose_le_choose 2 hm).trans (L.core_lower j))

lemma sensor_sat_ne (i : L.I) (x : L.Sat) :
    L.τ (L.sensor i) ≠ L.τ (L.sat x) := by
  obtain ⟨⟨j,_ | k⟩,z⟩ := x
  · let B : L.Block := ⟨j, none⟩
    have hh : L.a i + 1 ≤ L.finish B := by
      have ha := L.fits i
      have hb : 4 * Fintype.card L.I ≤ L.start B := L.large_start j
      have := L.size_min B
      unfold finish
      omega
    have hlt := (L.sensor_gap i).2.trans_le (Nat.choose_le_choose 2 hh)
    apply ne_of_lt
    apply hlt.trans_le
    rw [sat_count]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  · let B : L.Block := ⟨j,some k⟩
    have hm := L.finish_min B
    have hz : z.val < 2 := z.isLt
    have hsat : L.τ (L.sat ⟨B,z⟩) =
        (L.finish B).choose 2 + 1 + z.val * (L.finish B-1) := by
      exact L.sat_count ⟨B,z⟩
    change L.τ (L.sensor i) ≠ L.τ (L.sat ⟨B,z⟩)
    rcases show z.val = 0 ∨ z.val = 1 by omega with hz | hz
    · have := L.sensor_dichotomy i (L.finish B)
      rw [hsat,hz,zero_mul]
      omega
    · have h' := L.sensor_dichotomy i (L.finish B + 1)
      have hch : (L.finish B + 1).choose 2 = L.finish B + (L.finish B).choose 2 := by
        rw [Nat.choose_succ_succ' _ 1,Nat.choose_one_right]
      rw [hch] at h'
      rw [hsat,hz,one_mul]
      omega

theorem triangle_distinct : Function.Injective L.G.numTrianglesAtVertex := by
  intro u v h
  rcases u with i | x | j <;> rcases v with k | y | m
  · exact congrArg L.sensor (L.sensor_inj h)
  · exact (L.sensor_sat_ne i y h).elim
  · exact ((L.sensor_core_lt i m).ne h).elim
  · exact (L.sensor_sat_ne k x h.symm).elim
  · exact congrArg L.sat (L.sat_inj h)
  · exact (L.core_sat_ne m x h.symm).elim
  · exact ((L.sensor_core_lt k j).ne h.symm).elim
  · exact (L.core_sat_ne j y h).elim
  · exact congrArg L.core (L.core_strict.injective h)

end TriangleSpectrum.Layout
