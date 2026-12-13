module
public import XPath

@[expose] public section
namespace CGap
open Finset SimpleGraph


variable {b b' : ℕ → Bool} {n i : ℕ} {l r : Side} {c : ℕ → Ink}

lemma startOK : Valid c b 0 l r ↔
    (b 0 = false → l ≠ .fixed ∧ r ≠ .fixed ∧ (c 0).owed ≤ l.lamp+r.lamp) := by simp [Valid]

def Attains (c : ℕ → Ink) (n : ℕ) (l r : Side) (s : Hue) (p : ℕ) : Prop :=
  (∀ b, Valid c b n l r → dots b n + s.loss l r ≤ p) ∧
    ∃ b, Valid c b n l r ∧ dots b n + s.loss l r = p

lemma opt_start (c : ℕ → Ink) (l r : Side) :
    Attains c 0 l r (scan c 0).1 (scan c 0).2 := by
  have eq := first_rule (c 0) l r
  simp only [scan,Attains]
  rw [← eq]
  constructor
  · intro b h
    apply Nat.add_le_add_right
    rw [startOK] at h
    cases he : b 0
    · simp [single,h he,dots,he,dim]
    · simp [dots,he,dim]
  · by_cases h : l ≠ .fixed ∧ r ≠ .fixed ∧ (c 0).owed ≤ l.lamp+r.lamp
    · exact ⟨fun _ => false,by simpa [startOK] using h,by simp [dots,dim,single,h]⟩
    · exact ⟨fun _ => true,by simp [startOK],by simp [dots,dim,single,h]⟩

def extend (b : ℕ → Bool) (n : ℕ) (a : Bool) : ℕ → Bool :=
  fun i => if i = n+1 then a else b i

lemma extend_old (b : ℕ → Bool) (n : ℕ) (a : Bool) (i : ℕ) (hi : i ≤ n) :
    b i = extend b n a i := by simp [extend,show i ≠ n+1 by omega]

lemma extend_last (b : ℕ → Bool) (n : ℕ) (a : Bool) :
    extend b n a (n+1) = a := by simp [extend]

theorem opt (c : ℕ → Ink) (n : ℕ) (l r : Side) :
    Attains c n l r (scan c n).1 (scan c n).2 := by
  induction n generalizing r with
  | zero => exact opt_start c l r
  | succ n ih =>
    let a := c (n+1)
    let s := (scan c n).1
    have hg := step_rule s a l r
    dsimp only [a,s] at hg
    obtain ⟨hh,hg,hi⟩ := hg
    have hp := ih .lit
    have hq := ih (requirePrev (c (n+1)) r)
    simp only [Attains,scan]
    constructor
    · intro b h
      rw [dots_succ]
      cases he : b (n+1)
      · obtain ⟨he',hv⟩ := (drop_last he).mp h
        specialize hg he'
        have := hq.1 b hv
        change dots b n + 1 + _ ≤ _
        omega
      · have := hp.1 b ((keep_last he).mp h)
        change dots b n + 0 + _ ≤ _
        omega
    · rcases hi with hi|⟨he,hi⟩
      · obtain ⟨b,hv,hm⟩ := hp.2
        have e := extend_last b n true
        have f := extend_old b n true
        refine ⟨extend b n true,(keep_last e).mpr (hv.swap f),?_⟩
        rw [dots_succ,← dot_eq f,e]
        change dots b n + 0 + _ = _
        omega
      · obtain ⟨b,hv,hm⟩ := hq.2
        have e := extend_last b n false
        have f := extend_old b n false
        refine ⟨extend b n false,(drop_last e).mpr ⟨he,hv.swap f⟩,?_⟩
        rw [dots_succ,← dot_eq f,e]
        change dots b n + 1 + _ = _
        omega

end CGap
