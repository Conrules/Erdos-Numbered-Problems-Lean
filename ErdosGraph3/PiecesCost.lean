import ErdosGraph3.PiecesExcess

/-!
# A finite composition inequality for Ramsey numbers

If a piece takes at most e sites in excess of its order,
use that allowance only in the steps that charge the piece.
In particular a sequence of attachments along at most one
old vertex costs at most (a+j)(v−1) + 1 + je in total.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

variable {U V W : Type*} {P : SimpleGraph U} {R : SimpleGraph V} {H : SimpleGraph W}
  {S T A B : Finset W} {Y Z : Finset V} {C : Finset U}
  {a b c d i j k m n : ℕ}

variable {e : ℕ}

lemma Order.change {ok ok' : Finset W → Finset W → Prop} (p : Order ok A)
    (f : ∀ S B, B ⊆ S → B.Nonempty → ok S B → ok' S B) : Order ok' A := by
  induction p with
  | empty => exact .empty
  | last b t h _ ih => exact .last b t (f _ _ b t h) ih

def pieces (P : SimpleGraph U) (H : SimpleGraph W) (k e : ℕ) (S B : Finset W) :=
  Arrow P (H.induce (B : Set W)) (#B+e) ∧ #(rim H S B) ≤ k

variable [Fintype U] [Fintype V] [Fintype W]

theorem erdos_568_excess (P : SimpleGraph U) (H : SimpleGraph W)
    (cv : Covers P C) (cc : #C = j+1) (ap : 0 < a) (out : #(univ \ C) ≤ a)
    (plan : Order (pieces P H k e) univ)
    (size : loss a (Fintype.card W) k e j < Fintype.card V)
    (R : SimpleGraph V) : P ⊑ R ∨ H ⊑ Rᶜ := by
  let price (B : Finset W) :=
    if Arrow P (H.induce (B : Set W)) (#B+e) then #B+e else Fintype.card V + 1
  let _ := Fintype.card_pos_iff.mp (Nat.zero_le _ |>.trans_lt size)
  apply or_iff_not_imp_left.mpr
  intro no
  have p : Order (fun S B => price B ≤ #B+e ∧ #(rim H S B) ≤ k) univ := by
    apply plan.change
    rintro S B _ _ ⟨h,w⟩
    exact ⟨(if_pos h).le,w⟩
  have s : Supply H R univ price := by
    intro T _ _ Y h
    unfold price at h
    split at h
    · exact place_piece ‹Arrow P (H.induce (T : Set W)) (#T+e)› (fun _ _ t => t) no h
    have l := card_le_univ Y
    omega
  have u := limited_of_cover cv cc out no (univ : Finset V)
  exact (u.ordered ap s (card_le_univ _) (by rwa [card_univ]) Subset.rfl p).copy

theorem erdos_568_one_vertex (P : SimpleGraph U) (H : SimpleGraph W)
    (cv : Covers P C) (cc : #C = j+1) (ap : 0 < a) (out : #(univ \ C) ≤ a)
    (plan : Order (pieces P H 1 e) univ)
    (size : (a+j)*(Fintype.card W-1) + j*e < Fintype.card V)
    (R : SimpleGraph V) : P ⊑ R ∨ H ⊑ Rᶜ :=
  erdos_568_excess P H cv cc ap out plan (by rwa [loss_one]) R

#print axioms Order.change
#print axioms erdos_568_excess
#print axioms erdos_568_one_vertex
end Bounds568
