module
public import HDomain

@[expose] public section
namespace HG
open Finset SimpleGraph

open Node

variable {P : Input} {k : ℕ}


def color : Node P k → Bool
  | .fst | .snd | .x _ | .leaf _ | .p _ | .b _ | .ta _ | .tc _ => true
  | _ => false

lemma colors (P : Input) (k : ℕ) : bipartite (graph P k) := by
  refine ⟨color,?_⟩
  intro v w h
  change w ∈ nbr v at h
  cases v with
  | hub =>
    simp only [nbr, mem_union, mem_insert, mem_singleton, mem_image] at h
    rcases h with ((rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩ <;> simp [color]
  | fst =>
    simp [nbr] at h
    rcases h with rfl; simp [color]
  | snd =>
    simp [nbr] at h
    rcases h with rfl; simp [color]
  | x u =>
    simp only [nbr, mem_union, mem_insert, mem_singleton, mem_image] at h
    rcases h with (rfl | rfl | rfl) | ⟨_,_,rfl⟩ <;> simp [color]
  | l u =>
    simp [nbr] at h
    rcases h with rfl; simp [color]
  | r u =>
    simp [nbr] at h
    rcases h with rfl; simp [color]
  | y j =>
    simp only [nbr, mem_insert, mem_image] at h
    rcases h with rfl | ⟨_,_,rfl⟩ <;> simp [color]
  | leaf u =>
    simp [nbr] at h
    rcases h with rfl; simp [color]
  | p u =>
    simp [nbr] at h
    rcases h with rfl | rfl | rfl <;> simp [color]
  | a u =>
    simp [nbr] at h
    rcases h with rfl | rfl | rfl <;> simp [color]
  | b u =>
    simp [nbr] at h
    rcases h with rfl | rfl | rfl <;> simp [color]
  | c u =>
    simp [nbr] at h
    rcases h with rfl | rfl | rfl <;> simp [color]
  | ta u =>
    simp [nbr] at h
    rcases h with rfl; simp [color]
  | tb u =>
    simp [nbr] at h
    rcases h with rfl; simp [color]
  | tc u =>
    simp [nbr] at h
    rcases h with rfl; simp [color]

lemma center (P : Input) (k : ℕ) : centered (graph P k) hub := by
  have real (j : Fin P.m) : ∃ u, (graph P k).Adj (y j) (x u) := by
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (P.line j).card from lt_of_lt_of_le (by decide) (P.proper j))
    exact ⟨.inl v,mem_insert_of_mem (mem_image.mpr ⟨_,mem_image.mpr ⟨v,hv,rfl⟩,rfl⟩)⟩
  have prox (v : Node P k) : ∃ w : (graph P k).Walk v hub, w.length ≤ 4 := by
    have hx (u : Point P k) : (graph P k).Adj (x u) hub := by change hub ∈ nbr (x u); simp [nbr]
    have hp (i : Fin (tiles P)) : (graph P k).Adj (p i) hub := by change hub ∈ nbr (p i); simp [nbr]
    cases v with
    | hub => exact ⟨.nil,by simp⟩
    | fst => exact ⟨.cons (by change hub ∈ nbr _; simp [nbr]) .nil,by simp⟩
    | snd => exact ⟨.cons (by change hub ∈ nbr _; simp [nbr]) .nil,by simp⟩
    | x u => exact ⟨.cons (hx u) .nil,by simp⟩
    | l u => exact ⟨.cons (by change x u ∈ nbr _; simp [nbr]) (.cons (hx u) .nil),by simp⟩
    | r u => exact ⟨.cons (by change x u ∈ nbr _; simp [nbr]) (.cons (hx u) .nil),by simp⟩
    | y j =>
      obtain ⟨u,hu⟩ := real j
      exact ⟨.cons hu (.cons (hx u) .nil),by simp⟩
    | leaf j =>
      obtain ⟨u,hu⟩ := real j
      exact ⟨.cons (by change y j ∈ nbr _; simp [nbr]) (.cons hu (.cons (hx u) .nil)),by simp⟩
    | p i => exact ⟨.cons (hp i) .nil,by simp⟩
    | a i => exact ⟨.cons (by change p i ∈ nbr _; simp [nbr]) (.cons (hp i) .nil),by simp⟩
    | c i => exact ⟨.cons (by change p i ∈ nbr _; simp [nbr]) (.cons (hp i) .nil),by simp⟩
    | b i => exact ⟨.cons (by change a i ∈ nbr _; simp [nbr])
        (.cons (by change p i ∈ nbr _; simp [nbr]) (.cons (hp i) .nil)),by simp⟩
    | ta i => exact ⟨.cons (by change a i ∈ nbr _; simp [nbr])
        (.cons (by change p i ∈ nbr _; simp [nbr]) (.cons (hp i) .nil)),by simp⟩
    | tc i => exact ⟨.cons (by change c i ∈ nbr _; simp [nbr])
        (.cons (by change p i ∈ nbr _; simp [nbr]) (.cons (hp i) .nil)),by simp⟩
    | tb i => exact ⟨.cons (by change b i ∈ nbr _; simp [nbr])
        (.cons (by change a i ∈ nbr _; simp [nbr])
        (.cons (by change p i ∈ nbr _; simp [nbr]) (.cons (hp i) .nil))),by simp⟩
  intro v
  obtain ⟨w,hw⟩ := prox v
  exact ⟨w.reverse,by simpa using hw⟩

lemma conn (P : Input) (k : ℕ) : (graph P k).Connected := by
  let _ : Nonempty (Node P k) := ⟨hub⟩
  refine ⟨?_⟩
  intro u v
  obtain ⟨a,_⟩ := center P k u
  obtain ⟨b,_⟩ := center P k v
  exact ⟨a.reverse.append b⟩

end HG
