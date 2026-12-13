module
public import Layout
@[expose] public section

/-!
The core is a clique on indices 0,…,M. Satellite x sees its sensor, other
members of its own block, and core indices 0,…,rank x (ranks here start at 0).
-/
noncomputable section
open Finset SimpleGraph
namespace TriangleSpectrum.Layout

variable (L : Layout)

abbrev sensor (i : L.I) : L.V := .inl i
abbrev sat (x : L.Sat) : L.V := .inr (.inl x)
abbrev core (j : L.Core) : L.V := .inr (.inr j)

def rel : L.V → L.V → Prop
  | .inl _, .inl _ => False
  | .inl i, .inr (.inl x) => x.1.1 = i
  | .inr (.inl x), .inl i => x.1.1 = i
  | .inl _, .inr (.inr _) => False
  | .inr (.inr _), .inl _ => False
  | .inr (.inl x), .inr (.inl y) => x.1 = y.1 ∧ x ≠ y
  | .inr (.inl x), .inr (.inr j) => j.val ≤ L.rank x
  | .inr (.inr j), .inr (.inl x) => j.val ≤ L.rank x
  | .inr (.inr i), .inr (.inr j) => i ≠ j

def G : SimpleGraph L.V where
  Adj := L.rel
  symm := by
    constructor
    rintro (i | x | j) (i' | y | j')
    all_goals simp only [rel]
    all_goals first | exact id | exact Ne.symm | exact fun h => ⟨h.1.symm,h.2.symm⟩
  loopless := by
    constructor
    rintro (i | x | j) <;> simp [rel]

instance : DecidableRel L.G.Adj := fun _ _ => Classical.propDecidable _

@[simp] lemma adj_sensor_sensor (i j : L.I) : ¬L.G.Adj (L.sensor i) (L.sensor j) := id
@[simp] lemma adj_sensor_sat (i : L.I) (x : L.Sat) :
    L.G.Adj (L.sensor i) (L.sat x) ↔ x.1.1 = i := Iff.rfl
@[simp] lemma adj_sat_sensor (x : L.Sat) (i : L.I) :
    L.G.Adj (L.sat x) (L.sensor i) ↔ x.1.1 = i := Iff.rfl
@[simp] lemma adj_sensor_core (i : L.I) (j : L.Core) :
    ¬L.G.Adj (L.sensor i) (L.core j) := id
@[simp] lemma adj_core_sensor (j : L.Core) (i : L.I) :
    ¬L.G.Adj (L.core j) (L.sensor i) := id
@[simp] lemma adj_sat_sat (x y : L.Sat) :
    L.G.Adj (L.sat x) (L.sat y) ↔ x.1 = y.1 ∧ x ≠ y := Iff.rfl
@[simp] lemma adj_sat_core (x : L.Sat) (j : L.Core) :
    L.G.Adj (L.sat x) (L.core j) ↔ j.val ≤ L.rank x := Iff.rfl
@[simp] lemma adj_core_sat (j : L.Core) (x : L.Sat) :
    L.G.Adj (L.core j) (L.sat x) ↔ j.val ≤ L.rank x := Iff.rfl
@[simp] lemma adj_core_core (i j : L.Core) :
    L.G.Adj (L.core i) (L.core j) ↔ i ≠ j := Iff.rfl

lemma connected : L.G.Connected := by
  let root := L.core (⟨0, Nat.succ_pos L.M⟩ : L.Core)
  have hs (x : L.Sat) : L.G.Reachable (L.sat x) root :=
    SimpleGraph.Adj.reachable (show L.G.Adj (L.sat x) root from Nat.zero_le _)
  have h (x : L.V) : L.G.Reachable x root := by
    rcases x with i | x | j
    · let B : L.Block := ⟨i,none⟩
      let y : L.Sat := ⟨B,⟨0, lt_of_lt_of_le (by decide : 0 < 2) (L.size_min B)⟩⟩
      have hy : L.G.Adj (L.sensor i) (L.sat y) := rfl
      exact hy.reachable.trans (hs y)
    · exact hs x
    · by_cases he : j = ⟨0, Nat.succ_pos L.M⟩
      · subst j
        exact Reachable.refl _
      exact SimpleGraph.Adj.reachable (show L.G.Adj (L.core j) root from he)
  let _ : Nonempty L.V := ⟨root⟩
  exact ⟨fun x y => (h x).trans (h y).symm⟩

def paired (x : L.Sat) : L.Core := ⟨L.rank x, Nat.lt_succ_of_lt (L.rank_bound x)⟩
def next (x : L.Sat) : L.Core := ⟨L.rank x+1, Nat.succ_lt_succ (L.rank_bound x)⟩
def last : L.Core := ⟨L.M, Nat.lt_succ_self _⟩

def members (B : L.Block) : Finset L.V :=
  univ.image (fun j : Fin (L.size B) => L.sat ⟨B,j⟩)

def corePart (x : L.Sat) : Finset L.V :=
  univ.image (fun j : Fin (L.rank x+1) =>
    L.core ⟨j.val, lt_of_lt_of_le j.isLt (Nat.succ_le_succ (L.rank_bound x).le)⟩)

def suffix (x : L.Sat) : Finset L.V :=
  univ.image (fun j : Fin (L.size x.1 - x.2.val) =>
    L.sat ⟨x.1, ⟨x.2.val + j.val, by have := j.isLt; omega⟩⟩)

def surface (x : L.Sat) : Finset L.V := L.corePart x ∪ L.suffix x

lemma card_members (B : L.Block) : (L.members B).card = L.size B := by
  unfold members
  rw [card_image_of_injective]
  · exact card_fin _
  · intro i j h
    simpa [sat] using h

lemma card_corePart (x : L.Sat) : (L.corePart x).card = L.rank x + 1 := by
  unfold corePart
  rw [card_image_of_injective]
  · exact card_fin _
  · intro i j h
    apply Fin.ext
    have := congrArg (fun t : L.Core => t.val) (Sum.inr.inj (Sum.inr.inj h))
    exact this

lemma card_suffix (x : L.Sat) : (L.suffix x).card = L.size x.1 - x.2.val := by
  unfold suffix
  rw [card_image_of_injective]
  · exact card_fin _
  · intro i j h
    apply Fin.ext
    have := congrArg (fun t : L.Sat => t.2.val) (Sum.inl.inj (Sum.inr.inj h))
    exact Nat.add_left_cancel this

lemma card_surface (x : L.Sat) : (L.surface x).card = L.finish x.1 + 1 := by
  have hd : Disjoint (L.corePart x) (L.suffix x) := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    obtain ⟨j,_,h⟩ := mem_image.mp hv'
    cases h
  rw [surface,card_union_of_disjoint hd,card_corePart,card_suffix]
  have := x.2.isLt
  unfold finish rank
  omega

@[simp] lemma sensor_not_mem (x : L.Sat) (i : L.I) : L.sensor i ∉ L.surface x := by
  simp [surface,corePart,suffix,core,sat,sensor]

@[simp] lemma core_mem (x : L.Sat) (i : L.Core) :
    L.core i ∈ L.surface x ↔ i.val ≤ L.rank x := by
  simp only [surface, mem_union, corePart, suffix]
  constructor
  · intro h
    rcases h with h | h
    · obtain ⟨j,_,he⟩ := mem_image.mp h
      have hei := Sum.inr.inj (Sum.inr.inj he)
      subst i
      exact Nat.le_of_lt_succ j.isLt
    · obtain ⟨j,_,he⟩ := mem_image.mp h
      cases he
  · intro hi
    exact Or.inl (mem_image.mpr ⟨⟨i.val,Nat.lt_succ_of_le hi⟩,mem_univ _,rfl⟩)

@[simp] lemma sat_mem (x y : L.Sat) :
    L.sat y ∈ L.surface x ↔ y.1 = x.1 ∧ L.rank x ≤ L.rank y := by
  simp only [surface, mem_union, corePart, suffix]
  constructor
  · intro h
    rcases h with h | h
    · obtain ⟨j,_,he⟩ := mem_image.mp h
      cases he
    · obtain ⟨j,_,he⟩ := mem_image.mp h
      have he' := Sum.inl.inj (Sum.inr.inj he)
      subst y
      exact ⟨rfl, Nat.add_le_add_left (Nat.le_add_right _ _) _⟩
  · rintro ⟨he,hle⟩
    obtain ⟨B,i⟩ := x
    obtain ⟨C,j⟩ := y
    change C = B at he
    subst C
    change L.start B + i.val ≤ L.start B + j.val at hle
    have hlt : j.val - i.val < L.size B - i.val := by omega
    refine Or.inr (mem_image.mpr ⟨⟨j.val-i.val,hlt⟩,mem_univ _,?_⟩)
    simp only [sat, Sum.inr.injEq, Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and]
    apply Fin.ext
    dsimp
    omega


lemma by_site {P : L.V → Prop} (hs : ∀ i, P (L.sensor i)) (ha : ∀ x, P (L.sat x))
    (hc : ∀ j, P (L.core j)) : ∀ v, P v := by
  rintro (i | x | j)
  · exact hs i
  · exact ha x
  · exact hc j

lemma surface_clique (x : L.Sat) : L.G.IsClique (L.surface x) := by
  unfold SimpleGraph.IsClique
  change ∀ ⦃u⦄, u ∈ L.surface x → ∀ ⦃v⦄, v ∈ L.surface x → u ≠ v → L.G.Adj u v
  intro u hu v hv huv
  have hc : ∀ a ∈ L.surface x, ∀ b ∈ L.surface x, a ≠ b → L.G.Adj a b := by
    refine L.by_site ?_ ?_ ?_
    · intro i hi
      exact (L.sensor_not_mem x i hi).elim
    · intro y hy
      obtain ⟨hb,hr⟩ := (L.sat_mem x y).mp hy
      refine L.by_site ?_ ?_ ?_
      · intro i hi
        exact (L.sensor_not_mem x i hi).elim
      · intro z hz hyz
        exact (L.adj_sat_sat y z).mpr
          ⟨hb.trans ((L.sat_mem x z).mp hz).1.symm,fun e => hyz (congrArg L.sat e)⟩
      · intro j hj _
        exact (L.adj_sat_core y j).mpr (((L.core_mem x j).mp hj).trans hr)
    · intro j hj
      refine L.by_site ?_ ?_ ?_
      · intro i hi
        exact (L.sensor_not_mem x i hi).elim
      · intro z hz _
        exact (L.adj_core_sat j z).mpr
          (((L.core_mem x j).mp hj).trans ((L.sat_mem x z).mp hz).2)
      · intro k _ hjk
        exact (L.adj_core_core j k).mpr (fun e => hjk (congrArg L.core e))
  exact hc u hu v hv huv

lemma common_count (x : L.Sat) :
    (L.G.neighborFinset (L.sat x) ∩ L.G.neighborFinset (L.core (L.paired x))).card =
      L.finish x.1 - 1 := by
  have he : L.G.neighborFinset (L.sat x) ∩ L.G.neighborFinset (L.core (L.paired x)) =
      ((L.surface x).erase (L.sat x)).erase (L.core (L.paired x)) := by
    apply Finset.ext
    refine L.by_site ?_ ?_ ?_
    · intro i
      simp
    · intro y
      rw [mem_inter, L.G.mem_neighborFinset, L.G.mem_neighborFinset, adj_sat_sat,
        adj_core_sat, mem_erase, mem_erase, sat_mem]
      have h₁ : L.sat y ≠ L.core (L.paired x) := by simp [sat,core]
      have h₂ : (L.sat y ≠ L.sat x) ↔ x ≠ y := by simp [sat,ne_comm]
      rw [h₂, and_iff_right h₁]
      change (_ ∧ L.rank x ≤ L.rank y) ↔ _
      grind
    · intro j
      rw [mem_inter, L.G.mem_neighborFinset, L.G.mem_neighborFinset, adj_sat_core,
        adj_core_core, mem_erase, mem_erase, core_mem]
      have h₁ : L.core j ≠ L.sat x := by simp [core,sat]
      have h₂ : (L.core j ≠ L.core (L.paired x)) ↔ L.paired x ≠ j := by simp [core,ne_comm]
      rw [h₂, and_iff_right h₁,and_comm]
  have h₁ : L.sat x ∈ L.surface x := by simp
  have h₂ : L.core (L.paired x) ∈ (L.surface x).erase (L.sat x) :=
    mem_erase.mpr ⟨by simp [core,sat],(L.core_mem x _).mpr le_rfl⟩
  rw [he,card_erase_of_mem h₂,card_erase_of_mem h₁,card_surface]
  omega

end TriangleSpectrum.Layout
