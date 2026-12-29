import ErdosGraph3.PiecesDescent

/-!
# Geometric interpolation of the host sizes

The room required at depth i has j-th power mⁱ x^(j−i).
When a piece has w earlier boundary vertices, the condition
(w+1)ʲ x ≤ m lets us pay x plus w times the red degree,
or else descend to a host at depth i−1. The argument uses
natural numbers and does not lose a factor to rounding.
-/

noncomputable section
namespace Bounds568
open Finset SimpleGraph Bounds567
open scoped Classical

variable {i j w x m n d : ℕ}

def enough (m x j i n : ℕ) := m^i*x^(j-i) ≤ n^j

lemma root_order (hj : 0 < j) (h : x^j ≤ n^j) : x ≤ n := by
  by_contra! e
  exact (Nat.pow_lt_pow_left e hj.ne').not_ge h

lemma enough.smaller {y : ℕ} (h : enough m x j i n) (sub : y ≤ x) :
    enough m y j i n :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sub _)).trans h

lemma enough.first (hj : 0 < j) (h : enough m x j 0 n) : x ≤ n :=
  root_order hj (by simpa [enough] using h)

lemma enough.last (j x : ℕ) (h : m ≤ n) : enough m x j j n := by
  simpa [enough] using Nat.pow_le_pow_left h j

lemma enough.buffer (ij : i < j) (h : enough m x j (i+1) n)
    (wgt : (w+1)^j*x ≤ m) : (w+1)*x ≤ n := by
  have hj : 0 < j := by omega
  have xm : x ≤ m := by
    have p : 1 ≤ (w+1)^j := Nat.one_le_pow j (w+1) (by omega)
    exact (Nat.le_mul_of_pos_left x p).trans wgt
  apply root_order hj
  calc
    _ = ((w+1)^j*x)*(x^i*x^(j-(i+1))) := by
      rw [mul_pow,← pow_add,mul_assoc,← pow_succ']
      congr 2
      omega
    _ ≤ m*(m^i*x^(j-(i+1))) := Nat.mul_le_mul wgt
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left xm i))
    _ = m^(i+1)*x^(j-(i+1)) := by rw [← mul_assoc,← pow_succ']
    _ ≤ _ := h

lemma enough.pay (ij : i < j) (h : enough m x j (i+1) n)
    (wgt : (w+1)^j*x ≤ m) (no : ¬ enough m x j i d) : x + w*d ≤ n := by
  have a := h.buffer ij wgt
  have b : (w+1)*d ≤ n := by
    apply root_order (by omega : 0 < j)
    have t : d^j ≤ m^i*x^(j-i) := (lt_of_not_ge no).le
    calc
      _ = (w+1)^j*d^j := mul_pow _ _ _
      _ ≤ (w+1)^j*(m^i*x^(j-i)) := Nat.mul_le_mul_left _ t
      _ = ((w+1)^j*x)*(m^i*x^(j-(i+1))) := by
        rw [show j-i = j-(i+1)+1 by omega,pow_succ]
        ac_rfl
      _ ≤ m*(m^i*x^(j-(i+1))) := Nat.mul_le_mul_right _ wgt
      _ = m^(i+1)*x^(j-(i+1)) := by rw [← mul_assoc,← pow_succ']
      _ ≤ _ := h
  apply le_of_mul_le_mul_left _ (Nat.succ_pos w)
  linarith only [a,Nat.mul_le_mul_left w b]

#print axioms enough.first
#print axioms enough.last
#print axioms enough.buffer
#print axioms enough.pay
end Bounds568
