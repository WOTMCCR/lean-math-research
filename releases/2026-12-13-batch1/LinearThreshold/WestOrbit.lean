module
public import WestLegal

@[expose] public section
namespace West
open Finset
set_option linter.unusedSectionVars false
variable {A : Type} [Fintype A] [DecidableEq A]

theorem send_set (D E : Finset A) (he : D.card = E.card) :
    ∃ p : Equiv.Perm A, D.image p = E := by
  let f := equivOfCardEq he
  let g : {x : A // x ∉ D} ≃ {x : A // x ∉ E} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,
      Fintype.card_congr f])
  let p := (Equiv.sumCompl (· ∈ D)).symm.trans
    ((Equiv.sumCongr f g).trans (Equiv.sumCompl (· ∈ E)))
  refine ⟨p,eq_of_subset_of_card_le ?_ (by rw [card_image_of_injective _ p.injective,he])⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  dsimp only [p,Equiv.trans_apply]
  rw [Equiv.sumCompl_symm_apply_of_pos hy]
  exact (f ⟨y,hy⟩).2

theorem undo (p : Equiv.Perm A) (D : Finset A) : (D.image p).image p.symm = D := by
  simp [image_image, Function.comp_def]

def family (A : Type) [Fintype A] (t : ℕ) : Finset (Finset A) :=
  (univ : Finset A).powersetCard t

@[simp] theorem mem_family {t : ℕ} {D : Finset A} :
    D ∈ family A t ↔ D.card = t := by simp [family]

@[simp] theorem family_card (t : ℕ) :
    (family A t).card = (Fintype.card A).choose t := by simp [family]

theorem orbit_fixed (p : Equiv.Perm A) (B : Finset (Finset A)) {t : ℕ}
    (hb : B ⊆ family A t) :
    ((family A t).filter fun D => D.image p ∈ B).card = B.card := by
  refine card_nbij' (fun D => D.image p) (fun D => D.image p.symm) ?_ ?_ ?_ ?_
  · intro D h
    exact (mem_filter.mp h).2
  · intro D h
    refine mem_filter.mpr ⟨mem_family.mpr ?_,?_⟩
    · rw [card_image_of_injective _ p.symm.injective]; exact mem_family.mp (hb h)
    · rw [show (D.image p.symm).image p = D from undo p.symm D]; exact h
  · intro D _; exact undo _ _
  · intro D _; exact undo p.symm D

noncomputable def count_orbit (B : Finset (Finset A)) (D : Finset A) :=
  ((perms A).filter fun p : Equiv.Perm A => D.image p ∈ B).card

theorem orbit_same (B : Finset (Finset A)) {D E : Finset A} (he : D.card = E.card) :
    count_orbit B D = count_orbit B E := by
  obtain ⟨q,rfl⟩ := send_set D E he
  refine card_nbij' (fun p => q.symm.trans p) (fun p => q.trans p) ?_ ?_ ?_ ?_
  · intro p h
    refine mem_filter.mpr ⟨mem_perms _,?_⟩
    simpa [image_image,Function.comp_def] using (mem_filter.mp h).2
  · intro p h
    refine mem_filter.mpr ⟨mem_perms _,?_⟩
    simpa [image_image,Function.comp_def] using (mem_filter.mp h).2
  · intro p _; simp [← Equiv.trans_assoc]
  · intro p _; simp [← Equiv.trans_assoc]

theorem orbit_average (B : Finset (Finset A)) {t : ℕ} (hb : B ⊆ family A t)
    (D : Finset A) (hd : D ∈ family A t) :
    (family A t).card * count_orbit B D = (perms A).card * B.card := by
  calc
    _ = ∑ E ∈ family A t, count_orbit B E := by
      exact (sum_const_nat fun E hE =>
        orbit_same B ((mem_family.mp hE).trans (mem_family.mp hd).symm)).symm
    _ = ∑ p ∈ perms A, ((family A t).filter fun E => E.image p ∈ B).card :=
      trans_count (family A t) (perms A) (fun E p => E.image p ∈ B)
    _ = _ := sum_const_nat fun p _ => orbit_fixed p B hb

def retained (B S : Finset (Finset A)) (p : Equiv.Perm A) :=
  S.filter (fun D => D.image p ∈ B)

theorem choose_perm (B S : Finset (Finset A)) {t L : ℕ}
    (hb : B ⊆ family A t) (hs : S ⊆ family A t)
    (Q : Finset (Equiv.Perm A)) (hQ : (perms A).card ≤ L * Q.card) :
    ∃ p ∈ Q, (family A t).card * (retained B S p).card ≤ L * B.card * S.card := by
  have hpos : 0 < Q.card := Nat.pos_of_ne_zero (fun he => by
    have := perms_pos A
    rw [he,mul_zero] at hQ
    omega)
  by_contra! h
  have hlt : Q.card * (L * B.card * S.card) <
      ∑ p ∈ Q, (family A t).card * (retained B S p).card := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_lt_sum_of_nonempty (card_pos.mp hpos) h
  apply (not_le.mpr hlt)
  calc
    _ ≤ ∑ p ∈ perms A, (family A t).card * (retained B S p).card :=
      sum_le_sum_of_subset fun p _ => mem_perms _
    _ = (family A t).card * ∑ D ∈ S, count_orbit B D := by
      rw [← mul_sum]
      exact congrArg ((family A t).card * ·) (trans_count (perms A) S (fun p D => D.image p ∈ B))
    _ = S.card * ((perms A).card * B.card) := by
      rw [mul_sum]
      exact sum_const_nat fun D hD => orbit_average B hb D (hs hD)
    _ ≤ S.card * (L * Q.card * B.card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hQ)
    _ = _ := by ring

end West
