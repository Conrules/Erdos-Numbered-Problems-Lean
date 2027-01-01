import ErdosGraph3.BookDegreeConvex

/-!
# Tangent and edge comparison inequalities

Use the left slope at each positive degree. The tangent
bound holds for all integer degrees on either side.
Interchanging the excess degrees across the endpoints
of an edge only increases their pairing with the slopes.
-/

noncomputable section
namespace Bounds159.Weight
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T P Q : Finset V}
  {x y z : V} {k m n d a b r t : ℕ}

lemma left_slope (r : ℕ) (p : 1 ≤ a) (t : a ≤ b) : slope r b ≤ slope r a := by
  induction b, t using Nat.le_induction with
  | base => exact le_rfl
  | succ b u ih => exact (convex (p.trans u) r).trans ih

lemma lower (r : ℕ) (t : a ≤ b) : f r b + ((b:ℝ)-a)*slope r b ≤ f r a := by
  induction b, t using Nat.le_induction with
  | base => simp
  | succ b u ih =>
    have z : ((b:ℝ)-a) * slope r (b+1) ≤ ((b:ℝ)-a)*slope r b := by
      rcases Nat.eq_zero_or_pos b with i|i
      · have q : a = 0 := by omega
        simp [i,q]
      exact mul_le_mul_of_nonneg_left (convex i r) (sub_nonneg.mpr (by exact_mod_cast u))
    have j : slope r (b+1) = f r b - f r (b+1) := by rw [slope,Nat.add_sub_cancel]
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [ih,z,j]

lemma higher (r : ℕ) (p : 1 ≤ a) (t : a ≤ b) :
    f r a + ((a:ℝ)-b)*slope r a ≤ f r b := by
  induction b, t using Nat.le_induction with
  | base => simp
  | succ b u ih =>
    have z := left_slope r p (show a ≤ b+1 by omega)
    rw [show slope r (b+1) = f r b-f r (b+1) by rw [slope,Nat.add_sub_cancel]] at z
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [ih,z]

lemma tangent (r : ℕ) (p : 1 ≤ a) (b : ℕ) :
    f r a + ((a:ℝ)-b)*slope r a ≤ f r b :=
  (le_total a b).elim (higher r p) (lower r)

lemma excess_mono (r : ℕ) : Monotone (excess r) := by
  intro a b u
  unfold excess
  exact Nat.cast_le.mpr (Nat.sub_le_sub_right u _)

theorem exchange (r : ℕ) (p : 1 ≤ a) (q : 1 ≤ b) :
    excess r a*slope r a + excess r b*slope r b ≤
    excess r b*slope r a + excess r a*slope r b := by
  rcases le_total a b with t|t
  · linarith only [mul_nonneg (sub_nonneg.mpr (excess_mono r t))
      (sub_nonneg.mpr (left_slope r p t))]
  linarith only [mul_nonneg (sub_nonneg.mpr (excess_mono r t))
    (sub_nonneg.mpr (left_slope r q t))]

#print axioms lower
#print axioms higher
#print axioms tangent
#print axioms exchange
end Bounds159.Weight
