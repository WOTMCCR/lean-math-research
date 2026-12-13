module
public import WHit
public import HWeights

@[expose] public section
namespace WG.Six
open Finset SimpleGraph


open HG

def act (b : Bool) (u : Fin 6) : Fin 6 :=
  if b then match u.val with
    | 0 => 1
    | 1 => 2
    | 2 => 0
    | 3 => 4
    | 4 => 5
    | _ => 3
  else match u.val with
    | 0 => 1
    | 1 => 0
    | 2 => 3
    | 3 => 2
    | 4 => 5
    | _ => 4

def rev (b : Bool) (u : Fin 6) := if b then act b (act b u) else act b u

def pick (b : Bool) (u : Fin 6) : Bool :=
  if b then u != 2 && u != 5 else u.val % 2 == 0

lemma inv : ∀ b u, act b (rev b u) = u ∧ rev b (act b u) = u := by decide
lemma free : ∀ b u, u ≠ act b u := by decide
lemma cover : ∀ b u, pick b u = true ∨ pick b (act b u) = true := by decide

abbrev Block (i j : ℕ) := Fin i ⊕ Fin j

def mode {i j : ℕ} : Block i j → Bool
  | .inl _ => true
  | .inr _ => false

variable {i j : ℕ}
abbrev Cell6 (i j : ℕ) := Block i j × Fin 6

def nxt (x : Cell6 i j) : Cell6 i j := (x.1,act (mode x.1) x.2)
def prev (x : Cell6 i j) : Cell6 i j := (x.1,rev (mode x.1) x.2)

lemma two_sided (x : Cell6 i j) : nxt (prev x) = x ∧ prev (nxt x) = x := by
  rcases x with ⟨b,u⟩
  simp [nxt,prev,(inv (mode b) u).1,(inv (mode b) u).2]

lemma ne (x : Cell6 i j) : x ≠ nxt x := fun h => free _ _ (congrArg Prod.snd h)

variable (e : Cell6 i j ≃ Fin ((i+j)*6))

abbrev block : Input where
  n := (i+j)*6
  m := (i+j)*6
  line x := {x,e (nxt (e.symm x))}
  proper x := by
    have hn : x ≠ e (nxt (e.symm x)) := by
      intro h
      exact ne _ (e.injective ((e.apply_symm_apply x).trans h))
    simp [hn]

lemma proper (x : Fin (block e).m) : ((block e).line x).card = 2 := by
  change ({x,e (nxt (e.symm x))} : Finset _).card = 2
  have hn : x ≠ e (nxt (e.symm x)) := by
    intro h
    exact ne _ (e.injective ((e.apply_symm_apply x).trans h))
  simp [hn]

lemma freq (k : ℕ) (w : Fin (block e).n) :
    (atPoint (P:=block e) (k:=k) (.inl w)).card = 2 := by
  change Fin ((i+j)*6) at w
  obtain ⟨v,rfl⟩ := e.surjective w
  have h : atPoint (P:=block e) (k:=k) (.inl (e v)) = {e v,e (prev v)} := by
    ext z
    change Fin ((i+j)*6) at z
    obtain ⟨u,rfl⟩ := e.surjective z
    simp [atPoint,lineP,block]
    constructor
    · rintro (rfl|hh)
      · exact Or.inl rfl
      · subst v
        exact Or.inr (two_sided _).2.symm
    · rintro (rfl|rfl)
      · exact Or.inl rfl
      · exact Or.inr (two_sided _).1.symm
  have hv : v ≠ prev v := by
    intro hh
    have ht := (two_sided v).1
    rw [← hh] at ht
    exact ne _ ht.symm
  rw [h]
  simp [hv]

end WG.Six
