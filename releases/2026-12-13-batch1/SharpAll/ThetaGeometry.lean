module
public import ThetaDefs

@[expose] public section

namespace Equality
open Finset SimpleGraph Total
variable {V : Type*} {G : SimpleGraph V} [Fintype V]
  {T : Theta G} {x : V} {i j : ℕ} {p q : Fin 3}

namespace Theta

lemma cases3 : ∀ p : Fin 3, p = 0 ∨ p = 1 ∨ p = 2 := by decide

lemma pos (T : Theta G) (p : Fin 3) : 0 < (T.arm p).k :=
  (T.arm p).nonzero T.ne

def size (T : Theta G) : ℕ := (T.arm 0).k + (T.arm 1).k + (T.arm 2).k

lemma large (T : Theta G) : 5 ≤ T.size := by
  have := T.simple 0 1 (by decide)
  have := T.simple 1 2 (by decide)
  have := T.simple 0 2 (by decide)
  unfold size
  omega

lemma away (h : (T.arm p).Internal x) (hpq : p ≠ q)
    (hj : j ≤ (T.arm q).k) : x ≠ (T.arm q).val j := by
  intro he
  rcases (T.arm q).origin hj with e|e|e
  · exact h.ne_start (he.trans e)
  · exact h.ne_last (he.trans e)
  · exact T.apart p q hpq x h (he.symm ▸ e)

lemma first_distinct (T : Theta G) (h : p ≠ q) :
    (T.arm p).val 1 ≠ (T.arm q).val 1 := by
  have hp := T.pos p
  have hq := T.pos q
  have hs := T.simple p q h
  by_cases h' : 1 < (T.arm p).k
  · exact away ⟨1,by decide,h',rfl⟩ h hq
  · exact Ne.symm (away ⟨1,by decide,by omega,rfl⟩ (Ne.symm h) hp)

lemma last_distinct (T : Theta G) (h : p ≠ q) :
    (T.arm p).val ((T.arm p).k-1) ≠ (T.arm q).val ((T.arm q).k-1) := by
  have hp := T.pos p
  have hq := T.pos q
  have hs := T.simple p q h
  by_cases h' : 1 < (T.arm p).k
  · exact away ⟨_,by omega,by omega,rfl⟩ h (by omega)
  · exact Ne.symm (away ⟨_,by omega,by omega,rfl⟩ (Ne.symm h) (by omega))

variable [DecidableEq V]

def verts (T : Theta G) :=
  insert T.a (insert T.b
    ((T.arm 0).middle ∪ (T.arm 1).middle ∪ (T.arm 2).middle))

lemma mem_verts : x ∈ T.verts ↔ x = T.a ∨ x = T.b ∨ ∃ p, (T.arm p).Internal x := by
  simp only [verts,mem_insert,mem_union,Spine.mem_middle]
  have hor : ((T.arm 0).Internal x ∨ (T.arm 1).Internal x) ∨ (T.arm 2).Internal x ↔
      ∃ p, (T.arm p).Internal x := by
    constructor
    · rintro ((h|h)|h)
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
    · rintro ⟨p,h⟩
      rcases cases3 p with rfl|rfl|rfl
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr h
  rw [hor]

lemma left_in (T : Theta G) : T.a ∈ T.verts := mem_verts.mpr (.inl rfl)
lemma right_in (T : Theta G) : T.b ∈ T.verts := mem_verts.mpr (.inr (.inl rfl))
lemma nonempty (T : Theta G) : T.verts.Nonempty := ⟨_,T.left_in⟩

lemma in_verts (T : Theta G) (p : Fin 3) (hi : i ≤ (T.arm p).k) :
    (T.arm p).val i ∈ T.verts := by
  rw [mem_verts]
  rcases (T.arm p).origin hi with h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨p,h⟩)

lemma place (h : x ∈ T.verts) :
    ∃ p i, i ≤ (T.arm p).k ∧ (T.arm p).val i = x := by
  rcases mem_verts.mp h with rfl|rfl|⟨p,i,_,hi,rfl⟩
  · exact ⟨0,0,Nat.zero_le _,(T.arm 0).start⟩
  · exact ⟨0,_,le_refl _,(T.arm 0).last⟩
  · exact ⟨p,i,hi.le,rfl⟩

lemma disjoint (T : Theta G) (h : p ≠ q) :
    Disjoint (T.arm p).middle (T.arm q).middle := by
  rw [Finset.disjoint_left]
  exact fun v hv hw => T.apart p q h _ (Spine.mem_middle.mp hv) (Spine.mem_middle.mp hw)

lemma sum_verts (T : Theta G) (f : V → ℕ) :
    ∑ x ∈ T.verts, f x =
    f T.a + f T.b + ∑ x ∈ (T.arm 0).middle, f x +
    ∑ x ∈ (T.arm 1).middle, f x + ∑ x ∈ (T.arm 2).middle, f x := by
  have ha (p : Fin 3) : T.a ∉ (T.arm p).middle :=
    fun h => (Spine.mem_middle.mp h).ne_start rfl
  have hb (p : Fin 3) : T.b ∉ (T.arm p).middle :=
    fun h => (Spine.mem_middle.mp h).ne_last rfl
  have hd : Disjoint ((T.arm 0).middle ∪ (T.arm 1).middle) (T.arm 2).middle :=
    disjoint_union_left.mpr ⟨T.disjoint (by decide),T.disjoint (by decide)⟩
  unfold verts
  rw [sum_insert (by simp [T.ne,ha]),sum_insert (by simp [hb]),sum_union hd,
    sum_union (T.disjoint (p:=0) (q:=1) (by decide))]
  omega

lemma card (T : Theta G) : T.verts.card + 1 = T.size := by
  have h := T.sum_verts (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one,Spine.card_middle] at h
  have := T.pos 0
  have := T.pos 1
  have := T.pos 2
  unfold size
  omega

lemma order (T : Theta G) : 2 < Fintype.card V := by
  have := T.card
  have := T.large
  have := card_le_univ T.verts
  omega

end Theta
end Equality
