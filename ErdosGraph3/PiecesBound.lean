import ErdosGraph3.PiecesOrder

/-!
# Ramsey bounds for graphs with dense pieces

Write j+1 for the size of a vertex cover of P and a for the
number of vertices outside it, raised to at least one. A target
built one piece at a time along at most k earlier vertices satisfies
R(P,H) ≤ (k+1)ʲ(a |H| + M) when each piece alone costs at most M.
A quadratic bound on cliques gives the corresponding linear bound
for pieces of order at most √m, where m counts the target edges.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

variable {U V W : Type*} {P : SimpleGraph U} {R : SimpleGraph V} {H : SimpleGraph W}
  {S T A B : Finset W} {Y Z : Finset V} {C : Finset U}
  {a b c d i j k m n : ℕ}

variable [Fintype U] [Fintype V] [Fintype W]

def blockTest (P : SimpleGraph U) (H : SimpleGraph W) (m k : ℕ)
    (S B : Finset W) : Prop :=
  Arrow P (H.induce (B : Set W)) m ∧ #(rim H S B) ≤ k

theorem erdos_568_pieces (P : SimpleGraph U) (H : SimpleGraph W)
    (cv : Covers P C) (cc : #C = j+1) (ap : 0 < a) (out : #(univ \ C) ≤ a)
    (mp : 0 < m) (plan : Order (blockTest P H m k) univ)
    (size : (k+1)^j*(a*Fintype.card W + m) ≤ Fintype.card V)
    (R : SimpleGraph V) : P ⊑ R ∨ H ⊑ Rᶜ := by
  let price (B : Finset W) :=
    if Arrow P (H.induce (B : Set W)) m then m else Fintype.card V + 1
  let g : Finset W → ℕ := fun _ => a*Fintype.card W + m
  have t : Assembly H price a j ((k+1)^j*(a*Fintype.card W + m)) univ
      (a*Fintype.card W + m) := by
    apply plan.assembly (g := g) (fun _ _ _ => le_rfl)
    rintro S _ B _ _ ⟨q,b⟩
    have s := Nat.mul_le_mul_left a (card_le_univ S)
    have l := (card_le_univ (S \ B)).trans (Nat.le_mul_of_pos_left _ ap)
    unfold price g
    rw [if_pos q]
    exact ⟨by omega,Nat.add_le_add_right l _,
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)⟩
  have pos : 0 < (k+1)^j*(a*Fintype.card W + m) := by positivity
  let _ := Fintype.card_pos_iff.mp (pos.trans_le size)
  apply t.ramsey ap cv cc out _ (Nat.le_mul_of_pos_left _ (by positivity)) pos size
  intro no T _ _ Y h
  unfold price at h
  split at h
  · exact place_piece ‹Arrow P (H.induce (T : Set W)) m› (fun _ _ e => e) no h
  have l := card_le_univ Y
  omega

theorem erdos_568_blocks (P : SimpleGraph U) (H : SimpleGraph W)
    [DecidableRel H.Adj] (cv : Covers P C) (cc : #C = j+1) (ap : 0 < a)
    (out : #(univ \ C) ≤ a) (q : Quadratic P c) (count : #H.edgeFinset = m)
    (mp : 0 < m) (active : ∀ x, ∃ y, H.Adj x y) (plan : Blocks H m k univ)
    (size : (k+1)^j*(2*a+c)*m ≤ Fintype.card V)
    (R : SimpleGraph V) : P ⊑ R ∨ H ⊑ Rᶜ := by
  have t := plan.assembly ap c j
  have s := size_no_isolates H active
  have u : a * #(univ : Finset W) + c*m ≤ (2*a+c)*m := by
    rw [card_univ]
    linarith only [Nat.mul_le_mul_left a (s.trans_eq (by rw [count]))]
  have z : 0 < Fintype.card W := by
    by_contra! e
    have l := deg_sum H
    have v : (univ : Finset W) = ∅ := card_eq_zero.mp (by rw [card_univ]; omega)
    rw [v,sum_empty] at l
    omega
  have g : 0 < (k+1)^j*(a * #(univ : Finset W) + c*m) := by rw [card_univ]; positivity
  rw [mul_assoc] at size
  have p := (Nat.mul_le_mul_left ((k+1)^j) u).trans size
  let _ := Fintype.card_pos_iff.mp (g.trans_le p)
  exact t.ramsey ap cv cc out (fun no => q.supply no _ _)
    (Nat.le_mul_of_pos_left _ (by positivity)) g p

#print axioms erdos_568_pieces
#print axioms erdos_568_blocks
end Bounds568
