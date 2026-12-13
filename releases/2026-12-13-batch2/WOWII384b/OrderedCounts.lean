module
public import Progressions
@[expose] public section

noncomputable section
open Finset SimpleGraph
namespace TriangleSpectrum.Layout
variable (L : Layout)

lemma finish_min (B : L.Block) : 2 ≤ L.finish B :=
  (L.size_min B).trans (Nat.le_add_left _ _)

lemma sat_count_idx (B : L.Block) (n : ℕ) (hn : n < L.size B) :
    L.τ (L.sat ⟨B,⟨n,hn⟩⟩) =
      (L.finish B).choose 2 + (L.size B - 1) + n * (L.finish B - 1) := by
  induction n with
  | zero =>
    rw [zero_mul,add_zero]
    exact L.first_sat _ rfl
  | succ n ih =>
    have hn' : n < L.size B := Nat.lt_of_succ_lt hn
    have h := L.step_sat ⟨B,⟨n, hn'⟩⟩ ⟨B,⟨n+1,hn⟩⟩ rfl
      (Nat.add_assoc (L.start B) n 1)
    rw [h, ih hn', Nat.succ_mul, ← Nat.add_assoc]

lemma sat_count (x : L.Sat) : L.τ (L.sat x) =
    (L.finish x.1).choose 2 + (L.size x.1 - 1) + x.2.val * (L.finish x.1 - 1) :=
  L.sat_count_idx x.1 x.2.val x.2.isLt

lemma core_strict : StrictAnti (fun j : L.Core => L.τ (L.core j)) := by
  apply Fin.strictAnti_iff_succ_lt.mpr
  intro i
  obtain ⟨x,hx⟩ := L.rank_exists i.isLt
  have he : L.paired x = i.castSucc := Fin.ext hx
  have he' : L.next x = i.succ := Fin.ext (congrArg Nat.succ hx)
  have h := L.step_core x
  rw [he,he'] at h
  have hd := L.finish_min x.1
  change L.τ (L.core i.succ) < L.τ (L.core i.castSucc)
  omega

lemma core_lower (j : L.Core) : L.M.choose 2 ≤ L.τ (L.core j) := by
  rw [← L.last_core]
  exact L.core_strict.antitone (show j ≤ L.last from Nat.le_of_lt_succ j.isLt)

lemma shift_choose (a b : ℕ) :
    a.choose 2 + b * a ≤ (a+b).choose 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.succ_mul,← Nat.add_assoc a b 1, Nat.choose_succ_succ' (a+b) 1,
      Nat.choose_one_right,show 1+1 = 2 by rfl]
    omega

lemma sat_lt_cut (x : L.Sat) :
    L.τ (L.sat x) < (L.finish x.1 + L.size x.1).choose 2 := by
  rw [sat_count]
  apply lt_of_lt_of_le _ (shift_choose (L.finish x.1) (L.size x.1))
  have ih := x.2.isLt
  have h₁ := L.size_min x.1
  have h₂ := L.finish_min x.1
  have h₃ := Nat.mul_le_mul_right (L.finish x.1 - 1)
    (show x.2.val ≤ L.size x.1 - 1 by omega)
  have hx : (L.size x.1 - 1) * (L.finish x.1 - 1) + (L.size x.1 - 1) +
      L.finish x.1 = L.size x.1 * L.finish x.1 := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ L.finish x.1),
      ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ L.size x.1)]
  omega

lemma sat_before {x y : L.Sat} (h : L.key x.1 < L.key y.1) :
    L.τ (L.sat x) < (L.finish y.1).choose 2 := by
  have hle : L.finish x.1 + L.size x.1 ≤ L.finish y.1 :=
    Nat.add_le_add (L.separated h) (L.size_mono h.le)
  exact (L.sat_lt_cut x).trans_le (Nat.choose_le_choose 2 hle)

lemma sat_strict {x y : L.Sat} (h : L.rank x < L.rank y) : L.τ (L.sat x) < L.τ (L.sat y) := by
  rcases lt_or_eq_of_le (L.key_of_le h.le) with h' | h'
  · apply lt_of_lt_of_le (L.sat_before h')
    rw [sat_count]
    omega
  have hb := L.key_inj h'
  have hsize : L.size x.1 - 1 = L.size y.1 - 1 := congrArg (fun B => L.size B - 1) hb
  rw [sat_count, sat_count, congrArg L.finish hb, hsize]
  unfold rank at h
  rw [congrArg L.start hb] at h
  have hd := L.finish_min y.1
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_add_lt_add_left h)
    (by omega : 0 < L.finish y.1 - 1)) _

lemma sat_inj : Function.Injective (fun x => L.τ (L.sat x)) := by
  intro x y h
  rcases lt_trichotomy (L.rank x) (L.rank y) with h' | h' | h'
  · exact ((L.sat_strict h').ne h).elim
  · exact L.rank_inj h'
  · exact ((L.sat_strict h').ne h.symm).elim

lemma rank_in_block (B : L.Block) {k : ℕ} (h₀ : L.start B ≤ k) (h₁ : k < L.finish B) :
    ∃ x : L.Sat, x.1 = B ∧ L.rank x = k := by
  unfold finish at h₁
  have hk : k - L.start B < L.size B := by omega
  exact ⟨⟨B,⟨k-L.start B,hk⟩⟩,rfl,Nat.add_sub_of_le h₀⟩

lemma top_core_count (B : L.Block) (hM : L.finish B = L.M)
    (j : L.Core) (hj : L.start B ≤ j.val) :
    L.τ (L.core j) = L.M.choose 2 + (L.M-j.val)*(L.M-1) := by
  have haux : ∀ k, L.start B ≤ k → ∀ hk : k ≤ L.M,
      L.τ (L.core ⟨k,Nat.lt_succ_of_le hk⟩) = L.M.choose 2 + (L.M-k)*(L.M-1) := by
    intro k h₀ hk
    induction hk using Nat.decreasingInduction with
    | self =>
      rw [Nat.sub_self,zero_mul,add_zero]
      exact L.last_core
    | of_succ k hk ih =>
      obtain ⟨x,hx,hr⟩ := L.rank_in_block B h₀ (hM.symm ▸ hk)
      have hp : L.paired x = ⟨k, Nat.lt_succ_of_le hk.le⟩ := Fin.ext hr
      have hn : L.next x = ⟨k+1, Nat.lt_succ_of_le hk⟩ := Fin.ext (congrArg Nat.succ hr)
      have hs := L.step_core x
      rw [hp,hn, hx, hM, ih (by omega)] at hs
      have hm : L.M - k = (L.M - (k+1)) + 1 := by omega
      rw [hs,hm,Nat.succ_mul,Nat.add_assoc]
  exact haux j.val hj (Nat.le_of_lt_succ j.isLt)

lemma core_sat_ne (j : L.Core) (x : L.Sat) : L.τ (L.core j) ≠ L.τ (L.sat x) := by
  rcases lt_or_eq_of_le (L.finish_le x.1) with h | h
  · obtain ⟨y,hy⟩ := L.rank_exists h
    have hxy : L.key x.1 < L.key y.1 := by
      by_contra! hp
      rcases lt_or_eq_of_le hp with hp | hp
      · have hs := L.separated hp
        have := L.rank_lt y
        unfold finish at hy
        omega
      · have hr := L.rank_lt y
        rw [L.key_inj hp] at hr
        omega
    have hlt := (L.sat_before hxy).trans_le (Nat.choose_le_choose 2 (L.finish_le y.1))
    exact (hlt.trans_le (L.core_lower j)).ne.symm
  · let B := x.1
    have hs : L.size B < L.M := L.size_lt B
    have ha : 2 ≤ L.size B := L.size_min B
    have hn : x.2.val < L.size B := x.2.isLt
    have hc : L.τ (L.sat x) = L.M.choose 2 + (L.size B - 1) + x.2.val * (L.M-1) := by
      rw [sat_count, h]
    have hgt (d : ℕ) (hd : x.2.val < d) :
        L.τ (L.sat x) < L.M.choose 2 + d*(L.M-1) := by
      have hh := Nat.mul_le_mul_right (L.M - 1) hd
      change (x.2.val+1)*(L.M-1) ≤ _ at hh
      rw [Nat.succ_mul] at hh
      omega
    by_cases hj : L.start B ≤ j.val
    · rw [L.top_core_count B h j hj]
      rcases lt_or_ge x.2.val (L.M-j.val) with hd | hd
      · exact (hgt _ hd).ne.symm
      · have := Nat.mul_le_mul_right (L.M-1) hd
        omega
    · have hB : L.start B ≤ L.M := by
        change L.start B + L.size B = L.M at h
        omega
      let j' : L.Core := ⟨L.start B,Nat.lt_succ_of_le hB⟩
      have hlt : L.τ (L.core j') < L.τ (L.core j) :=
        L.core_strict (show j < j' from Nat.lt_of_not_ge hj)
      have hj' := L.top_core_count B h j' le_rfl
      have hd : L.M - j'.val = L.size B := by
        change L.start B + L.size B = L.M at h
        change L.M - L.start B = _
        omega
      rw [hd] at hj'
      have := hgt _ hn
      omega

end TriangleSpectrum.Layout
