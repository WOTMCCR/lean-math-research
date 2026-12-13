module
public import WestLarge

@[expose] public section
namespace West
open Finset

def reg (k : ℕ) := min (k/2) ((k+26)/3)

def Claim (k L : ℕ) : Prop :=
  let r := reg k
  ∃ M : ℕ, L < M ∧ ∃ F : Finset (Finset (Fin M × Fin k)),
      F.card = r*M ∧
      (∀ E ∈ F, E.card = k) ∧
      (∀ E ∈ F, ∀ H ∈ F, E ≠ H → (E ∩ H).card ≤ 1) ∧
      (∀ x, (F.filter (fun E => x ∈ E)).card = r) ∧
      (∃ R : Fin r × Fin M → Finset (Fin M × Fin k),
        Function.Injective R ∧ F = univ.image R ∧ ∀ c x, ∃! i, x ∈ R (c,i)) ∧
      ∀ D : Finset (Fin M × Fin k), (∀ E ∈ F, ∃ x ∈ D, x ∈ E) →
        Fintype.card (Fin M × Fin k) + F.card < (k+1)*D.card ∧
        246*(Fintype.card (Fin M × Fin k) + F.card) < 245*(k+1)*D.card

theorem conclude {k M t r L : ℕ} (hk : 1 < k) (hm : L < M)
    (ht : t ≤ k*M) (hr : r = reg k)
    (ha : 246*(k+r)*M ≤ 245*(k+1)*t)
    (P : Finset (Equiv.Perm (Fin M × Fin k))) (hp : P.card = r)
    (hcl : clear P) (hsv : survivors t P = ∅) : Claim k L := by
  obtain ⟨F,hF,hk',hlin,hd,hR,hτ⟩ := realize P hp hcl
    (by simpa using hk) (by simpa [Fintype.card_prod,mul_comm] using ht) hsv
  simp only [Fintype.card_fin] at hF hk'
  unfold Claim
  dsimp only
  rw [← hr]
  refine ⟨M,hm,F,hF,hk',hlin,hd,hR,?_⟩
  intro D hD
  have h : 246*(Fintype.card (Fin M × Fin k) + F.card) < 245*(k+1)*D.card := by
    refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_left (hτ D hD)
      (Nat.mul_pos (by decide) (Nat.succ_pos _)))
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,hF]
    exact le_trans (le_of_eq (by ring)) ha
  rw [mul_assoc] at h
  rw [mul_assoc]
  omega

theorem from_certificate {k : ℕ} (L M t d b : ℕ) (hk : 1 < k) (hu : 0 < k*M)
    (ht : 2*t ≤ k*M) (hb : 0 < b) (hr : d+1 = reg k)
    (ha : 246*(k+(d+1))*M ≤ 245*(k+1)*t)
    (hc : Certificate k M t d b) : Claim k L := by
  obtain ⟨N,hN,P,hP,hcl,hsv⟩ := scaled_classes k M t d b L hk hu ht hb hc
  have hM : 0 < M := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hu;omega)
  apply conclude hk (lt_of_lt_of_le hN (Nat.le_mul_of_pos_left N hM)) _ hr _ P hP hcl hsv
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · rw [← mul_assoc,← mul_assoc (245*(k+1))]
    exact Nat.mul_le_mul_right _ ha

theorem thirty_three (L : ℕ) : Claim 33 L := by
  let N := L + 67108864
  obtain ⟨P,hP,hcl,hsv⟩ := bound33 (I := Fin (170*N)) (J := Fin 33) N
    (by unfold N;omega) (Fintype.card_fin _) (Fintype.card_fin _)
  exact conclude (by decide) (by unfold N;omega) (by omega) (by decide)
    (by omega) P hP hcl hsv

end West
