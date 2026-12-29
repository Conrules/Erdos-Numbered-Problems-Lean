import ErdosGraph3.PiecesProfile

/-!
# Measuring each piece by its excess over its order

If B can be forced in |B|+e vertices and has at most k
earlier boundary vertices, embedding it last costs at most
v+e+kd sites at red degree d. At k=1 this gives an additive
loss per red-neighbourhood restriction, and at e=0 recovers
the classical tree versus clique coefficient.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

variable {U V W : Type*} {P : SimpleGraph U} {R : SimpleGraph V} {H : SimpleGraph W}
  {S T A B : Finset W} {Y Z : Finset V} {C : Finset U}
  {a b c d i j k m n : ℕ}

variable {v e : ℕ}

def loss (a v k e : ℕ) : ℕ → ℕ
  | 0 => a*(v-1)
  | i+1 => v-1 + e + k*loss a v k e i

lemma Limited.initial [Nonempty V] (l : Limited R Y a 0) (ap : 0 < a)
    (order : #S ≤ v) (size : loss a v k e 0 < #Y) (H : SimpleGraph W) :
    Fits H R S Y := by
  have low : Degenerate H S (v-1) := by
    intro T sub ne
    obtain ⟨x,hx⟩ := ne
    have t := (card_le_card sub).trans order
    exact ⟨x,hx,by have := deg_lt H hx; omega⟩
  apply greedy low (D := a-1) (fun x hx => by have := l.zero x hx; omega)
  rw [loss,mul_comm] at size
  rw [Nat.mul_sub,mul_one]
  have u : v-1 ≤ (v-1)*a := Nat.le_mul_of_pos_right _ ap
  omega

lemma Limited.ordered [Nonempty V] {cost : Finset W → ℕ}
    (l : Limited R Y a j) (ap : 0 < a) (sup : Supply H R A cost)
    (order : #S ≤ v) (size : loss a v k e j < #Y) (sub : S ⊆ A)
    (p : Order (fun S B => cost B ≤ #B+e ∧ #(rim H S B) ≤ k) S) :
    Fits H R S Y := by
  induction j generalizing Y S with
  | zero => exact l.initial ap order size _
  | succ i ih =>
    induction p with
    | empty => exact ⟨fun _ => Classical.arbitrary V,by simp⟩
    | @last S B b ne h first prior =>
      by_cases high : ∃ x ∈ Y, loss a v k e i < deg R Y x
      · obtain ⟨x,hx,d⟩ := high
        exact (ih (l.down hx) order d sub (.last b ne h first)).mono near_subset
      push Not at high
      have c : #(S \ B) ≤ #S := card_le_card sdiff_subset
      have small := prior (c.trans order) (sdiff_subset.trans sub)
      apply attach_piece sub b ne sup small high
      have t := Nat.mul_le_mul_right (loss a v k e i) h.2
      have z := card_sdiff_add_card_eq_card b
      rw [loss] at size
      have q := h.1
      omega

lemma loss_one (a v e j : ℕ) : loss a v 1 e j = (a+j)*(v-1) + j*e := by
  induction j with
  | zero => simp [loss]
  | succ j ih =>
    rw [loss,ih]
    ring

#print axioms Limited.initial
#print axioms Limited.ordered
#print axioms loss_one
end Bounds568
