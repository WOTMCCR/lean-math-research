module
public import XOpt

@[expose] public section
namespace CGap
open Finset SimpleGraph


variable {c : ℕ → Ink} {b : ℕ → Bool} {n : ℕ}

def Can (a : Ink) (k : ℕ) : Prop := a ≠ .lock ∧ a.owed ≤ k

def Sig.gift : Sig → ℕ
| .force | .zero => 0
| .one => 1
| .pair => 2

lemma can_apply (a : Ink) (s : Sig) (k : ℕ) :
    Can (applySig s a) k ↔ s ≠ .force ∧ Can a (k+s.gift) := by
  cases a <;> cases s <;> simp [Can,applySig,Sig.gift,Ink.owed]

lemma Can.more {a : Ink} {u v : ℕ} (h : Can a u) (he : u ≤ v) : Can a v :=
  ⟨h.1,h.2.trans he⟩

def pairHelp (b : ℕ → Bool) (n : ℕ) : ℕ := lamp (b 0) + lamp (b n)

def message (c : ℕ → Ink) (n : ℕ) : Sig := (scan c n).1.info.1

lemma opt_upper {l r : Side} (h : Valid c b n l r) : dots b n ≤ (scan c n).2 :=
  (Nat.le_add_right _ _).trans ((opt c n l r).1 b h)

lemma opt_retained (c : ℕ → Ink) (n : ℕ) :
    ∃ b, Valid c b n .lit .lit ∧ dots b n = (scan c n).2 := by
  obtain ⟨b,h,e⟩ := (opt c n .lit .lit).2
  rw [(hue_info _).1,Nat.add_zero] at e
  exact ⟨b,h,e⟩

lemma can_get {l r : Side} (h : (scan c n).1.loss l r = 0) :
    ∃ b, Valid c b n l r ∧ dots b n = (scan c n).2 := by
  obtain ⟨b,hv,e⟩ := (opt c n l r).2
  rw [h,Nat.add_zero] at e
  exact ⟨b,hv,e⟩

lemma loss_free {l r : Side} (h : Valid c b n l r) (he : dots b n = (scan c n).2) :
    (scan c n).1.loss l r = 0 := by
  have := (opt c n l r).1 b h
  omega

lemma grant_upper (h : Valid c b n .dark .dark) (he : dots b n = (scan c n).2) :
    message c n ≠ .force ∧ pairHelp b n ≤ (message c n).gift := by
  have hh := loss_free h he
  simp only [message,(hue_info _).2,signalOf,hh,ne_eq,not_true_eq_false,↓reduceIte]
  split
  · simp only [pairHelp,Sig.gift,lamp]
    constructor
    · decide
    · split_ifs <;> omega
  · next h2 =>
    split
    · constructor
      · decide
      · have hno : ¬ (b 0 = true ∧ b n = true) := by
          rintro ⟨h0,hn⟩
          exact h2 (loss_free (fix_left.mpr ⟨fix_right.mpr ⟨h,hn⟩,h0⟩) he)
        simp only [pairHelp,Sig.gift,lamp]
        split_ifs <;> grind
    · next h1 =>
      have h0 : b 0 ≠ true := fun h0 => h1 (.inl (loss_free (fix_left.mpr ⟨h,h0⟩) he))
      have hn : b n ≠ true := fun hn => h1 (.inr (loss_free (fix_right.mpr ⟨h,hn⟩) he))
      simp [pairHelp,Sig.gift,lamp,h0,hn]

lemma grant_lower (c : ℕ → Ink) (n : ℕ) (h : message c n ≠ .force) :
    ∃ b, Valid c b n .dark .dark ∧ dots b n = (scan c n).2 ∧
      (message c n).gift ≤ pairHelp b n := by
  simp only [message,(hue_info _).2,signalOf] at h ⊢
  split_ifs at h ⊢ with h0 h2 h1
  · contradiction
  · obtain ⟨b,hv,e⟩ := can_get h2
    obtain ⟨ht,hb⟩ := fix_left.mp hv
    obtain ⟨hu,hb'⟩ := fix_right.mp ht
    exact ⟨b,hu,e,by simp [pairHelp,lamp,hb,hb',Sig.gift]⟩
  · rcases h1 with hl|hr
    · obtain ⟨b,hv,e⟩ := can_get hl
      obtain ⟨ht,hb⟩ := fix_left.mp hv
      exact ⟨b,ht,e,by simp [pairHelp,lamp,hb,Sig.gift]⟩
    · obtain ⟨b,hv,e⟩ := can_get hr
      obtain ⟨ht,hb⟩ := fix_right.mp hv
      exact ⟨b,ht,e,by simp [pairHelp,lamp,hb,Sig.gift]⟩
  · obtain ⟨b,hv,e⟩ := can_get (not_ne_iff.mp h0)
    exact ⟨b,hv,e,by simp [Sig.gift]⟩

end CGap
