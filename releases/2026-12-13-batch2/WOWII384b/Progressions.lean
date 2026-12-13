module
public import ClusterGraph
@[expose] public section

/-! Exact local triangle-count increments, with direct counts at the boundary. -/
noncomputable section
open Finset SimpleGraph
namespace TriangleSpectrum.Layout
variable (L : Layout)

abbrev τ (z : L.V) := L.G.numTrianglesAtVertex z

lemma step_core (x : L.Sat) :
    L.τ (L.core (L.paired x)) =
      L.τ (L.core (L.next x)) + (L.finish x.1 - 1) := by
  have hn : L.next x ≠ L.paired x := by
    intro h
    have h' : L.rank x + 1 = L.rank x := congrArg Fin.val h
    omega
  have hh := nested_increment L.G (L.core (L.next x)) (L.core (L.paired x)) (L.sat x)
    ((L.adj_core_core _ _).mpr hn) (by simp [next]) (by simp [paired])
    (by simp [sat,core])
  rw [Finset.inter_comm, common_count] at hh
  apply hh
  refine L.by_site ?_ ?_ ?_
  · intro i _ _ _
    simp
  · intro y _ _ hy
    have hne : L.rank y ≠ L.rank x := fun h => hy (congrArg L.sat (L.rank_inj h))
    rw [adj_core_sat,adj_core_sat]
    change L.rank x + 1 ≤ L.rank y ↔ L.rank x ≤ L.rank y
    omega
  · intro j h₁ h₂ _
    have hn₁ : L.next x ≠ j := fun e => h₁ (congrArg L.core e.symm)
    have hn₂ : L.paired x ≠ j := fun e => h₂ (congrArg L.core e.symm)
    simp [hn₁,hn₂]

lemma step_sat (x y : L.Sat) (hb : x.1 = y.1) (hr : L.rank x + 1 = L.rank y) :
    L.τ (L.sat y) = L.τ (L.sat x) + (L.finish y.1 - 1) := by
  have hxy : x ≠ y := by
    intro e
    subst y
    omega
  have hh := nested_increment L.G (L.sat x) (L.sat y) (L.core (L.paired y))
    ((L.adj_sat_sat _ _).mpr ⟨hb,hxy⟩) (by rw [adj_sat_core]; change ¬L.rank y ≤ L.rank x; omega)
    (by simp [paired]) (by simp [sat,core])
  rw [common_count] at hh
  apply hh
  refine L.by_site ?_ ?_ ?_
  · intro i _ _ _
    simp [hb]
  · intro z h₁ h₂ _
    have hn₁ : x ≠ z := fun e => h₁ (congrArg L.sat e.symm)
    have hn₂ : y ≠ z := fun e => h₂ (congrArg L.sat e.symm)
    simp [hb,hn₁,hn₂]
  · intro j _ _ hj
    have hne : j.val ≠ L.rank y := fun e => hj (congrArg L.core (Fin.ext e))
    rw [adj_sat_core,adj_sat_core]
    omega

@[simp] lemma sat_in_members (B : L.Block) (y : L.Sat) :
    L.sat y ∈ L.members B ↔ y.1 = B := by
  constructor
  · intro h
    obtain ⟨i,_,he⟩ := mem_image.mp h
    have hy := Sum.inl.inj (Sum.inr.inj he)
    subst y
    rfl
  · intro h
    subst B
    exact mem_image.mpr ⟨y.2,mem_univ _,rfl⟩

@[simp] lemma sensor_not_members (B : L.Block) (i : L.I) : L.sensor i ∉ L.members B := by
  simp [members,sensor,sat]

@[simp] lemma core_not_members (B : L.Block) (j : L.Core) : L.core j ∉ L.members B := by
  simp [members,core,sat]

lemma first_sat (x : L.Sat) (hi : x.2.val = 0) :
    L.τ (L.sat x) = (L.finish x.1).choose 2 + (L.size x.1 - 1) := by
  let C := (L.surface x).erase (L.sat x)
  have hm : L.sat x ∈ L.surface x := by simp
  have hc : L.G.IsClique C := by
    intro a ha b hb hne
    exact L.surface_clique x (mem_erase.mp ha).2 (mem_erase.mp hb).2 hne
  have hcs : L.sensor x.1.1 ∉ C := fun h => L.sensor_not_mem x x.1.1 (mem_erase.mp h).2
  have hmem (y : L.Sat) : L.sat y ∈ C ↔ x.1 = y.1 ∧ x ≠ y := by
    rw [show C = _ from rfl, mem_erase, sat_mem]
    have hxy : L.sat y ≠ L.sat x ↔ x ≠ y := by simp [sat,ne_comm]
    rw [hxy]
    constructor
    · exact fun h => ⟨h.2.1.symm,h.1⟩
    · rintro ⟨he,hne⟩
      refine ⟨hne,he.symm,?_⟩
      unfold rank
      rw [hi, Nat.add_zero, he]
      exact Nat.le_add_right _ _
  have he : L.G.neighborFinset (L.sat x) = insert (L.sensor x.1.1) C := by
    apply Finset.ext
    refine L.by_site ?_ ?_ ?_
    · intro i
      rw [mem_neighborFinset,adj_sat_sensor,mem_insert]
      have h : L.sensor i ∉ C := fun e => L.sensor_not_mem x i (mem_erase.mp e).2
      simp [h,sensor,eq_comm]
    · intro y
      rw [mem_neighborFinset,adj_sat_sat,mem_insert,hmem]
      simp [sat,sensor]
    · intro j
      rw [mem_neighborFinset,adj_sat_core,mem_insert]
      have hc1 : L.core j ≠ L.sensor x.1.1 := by simp [core,sensor]
      have hc2 : L.core j ≠ L.sat x := by simp [core,sat]
      rw [or_iff_right hc1,mem_erase,and_iff_right hc2,core_mem]
  have hf : C.filter (L.G.Adj (L.sensor x.1.1)) = (L.members x.1).erase (L.sat x) := by
    apply Finset.ext
    refine L.by_site ?_ ?_ ?_
    · intro i
      simp
    · intro y
      rw [mem_filter,hmem,adj_sensor_sat,mem_erase,sat_in_members]
      have hxy : L.sat y ≠ L.sat x ↔ x ≠ y := by simp [sat,ne_comm]
      rw [hxy]
      grind
    · intro j
      simp
  have hn : C.card = L.finish x.1 := by
    rw [show C = _ from rfl,card_erase_of_mem hm,card_surface]
    omega
  unfold τ
  rw [triangle_pairs,he,pairs_insert L.G C _ hcs,pairs_clique L.G C hc,hf,hn,
    card_erase_of_mem ((L.sat_in_members _ _).mpr rfl),card_members]

lemma last_core : L.τ (L.core L.last) = L.M.choose 2 := by
  let C := (univ.erase L.last).image L.core
  have he : L.G.neighborFinset (L.core L.last) = C := by
    apply Finset.ext
    refine L.by_site ?_ ?_ ?_
    · intro i
      rw [mem_neighborFinset]
      simp [C,core,sensor,G,rel]
    · intro y
      rw [mem_neighborFinset,adj_core_sat]
      have h : ¬L.last.val ≤ L.rank y := not_le_of_gt (L.rank_bound y)
      simp [h,C,core,sat]
    · intro j
      rw [mem_neighborFinset, adj_core_core]
      simp [C,core,ne_comm]
  have hc : L.G.IsClique C := by
    intro x hx y hy hxy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact (L.adj_core_core i j).mpr fun e => hxy (congrArg L.core e)
  have hcard : C.card = L.M := by
    unfold C
    rw [card_image_of_injective _ (show Function.Injective L.core from
      fun _ _ h => Sum.inr.inj (Sum.inr.inj h)),card_erase_of_mem (mem_univ _),card_fin]
    omega
  unfold τ
  rw [triangle_pairs,he,pairs_clique L.G C hc,hcard]

end TriangleSpectrum.Layout
