module
public import WCost
public import WBlind
public import HUpper
public import HAnn
public import HSparse
public import HGeo

@[expose] public section
namespace WG.Six
open Finset SimpleGraph


open HG

lemma numbered (t k : ℕ) (u : Fin (t+1)) :
    ∃ P : Input, P.n = 6*t ∧ P.m = 6*t ∧ (∀ j, (P.line j).card = 2) ∧
      (∀ w : Fin P.n, (atPoint (P:=P) (k:=k) (.inl w)).card = 2) ∧ tau P = 3*t+u.val := by
  let e : Cell6 u.val (t-u.val) ≃ Fin ((u.val + (t-u.val))*6) :=
    Fintype.equivFinOfCardEq (by simp [Cell6,Block])
  have hp : (u.val + (t-u.val))*6 = 6*t := by omega
  exact ⟨block e,hp,hp,proper e,freq e k,(value e).trans (by omega)⟩

lemma spectrum (t k : ℕ) :
    ∃ P : Fin (t+1) → Input,
      (∀ i j, blind (graph (P i) k) (graph (P j) k)) ∧
      ∀ i, let J := graph (P i) k
           Fintype.card (Node (P i) k) = 156*t + 9*k + 24 ∧
           J.edgeFinset.card = 180*t + 9*k + 26 ∧
           J.Connected ∧ bipartite J ∧ centered J Node.hub ∧ sparse J ∧
           J.annihilationNumber = 108*t + 7*k + 16 ∧
           J.kDominationNumber 2 = 111*t + 6*k + 17 + i.val := by
  choose P hp hm hq hf ht using numbered t k
  refine ⟨P,fun i j => eq_blind k (hq i) (hq j) (hf i) (hf j)
    ((hp i).trans (hp j).symm) ((hm i).trans (hm j).symm),?_⟩
  intro i
  dsimp only
  have hu : tiles (P i) = 18*t + 3 := by
    rw [tiles,inc,sum_const_nat (m:=2) (fun j _ => hq i j),card_univ,Fintype.card_fin,hp,hm]
    omega
  have hv : tips (P i) k = 72*t + 6*k + 11 := by
    rw [tips,hp,hm,hu]
    omega
  refine ⟨?_,?_,conn _ _,colors _ _,center _ _,degen k (hq i),?_,?_⟩
  · rw [order,hv,hp,hm,hu]
    omega
  · have he := edges (P i) k
    rw [hv,hu] at he
    omega
  · have ha := exact_a (P i) k
    rw [hv,hu] at ha
    omega
  · rw [exact_g,hv,hu,ht]
    omega

end WG.Six
