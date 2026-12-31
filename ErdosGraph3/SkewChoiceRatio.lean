import ErdosGraph3.SkewChoiceShift

/-!
# A binomial lower bound for a split sample

Insist that w vertices of a t-sample lie on one side of a
specified pair of disjoint half-sized sets, with the rest on the other.
-/

noncomputable section
namespace Bounds563.Select
open Finset SimpleGraph Real Bounds563
open scoped Classical Nat

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

lemma drawing (p : w ≤ t) (s : ℕ) :
    (s+1-t)^t ≤ s.descFactorial (t-w) * s.descFactorial w := by
  have l := Nat.sub_add_cancel p
  calc
    _ = (s+1-t)^(t-w) * (s+1-t)^w := by rw [←pow_add,l]
    _ ≤ _ := Nat.mul_le_mul
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_sub_le_descFactorial _ _))
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_sub_le_descFactorial _ _))

theorem ratio (h : 0 < n) (u : 4*t^2 ≤ n) (p : w ≤ t) :
    t.choose w * n.choose t ≤
      2 * 2^t * ((half n).choose (t-w) * (half n).choose w) := by
  let s := half n
  have j := (Nat.descFactorial_le_pow n t).trans (shift h u)
  rw [mul_pow,←mul_assoc] at j
  have r := j.trans (Nat.mul_le_mul_left _ (drawing p s))
  simp only [Nat.descFactorial_eq_factorial_mul_choose] at r
  have f := Nat.choose_mul_factorial_mul_factorial p
  rw [←f] at r
  apply Nat.le_of_mul_le_mul_left _ (show 0 < w ! * (t-w)! from Nat.mul_pos
    (Nat.factorial_pos _) (Nat.factorial_pos _))
  change w ! * (t-w)! * (t.choose w * n.choose t) ≤
    w ! * (t-w)! * (2 * 2^t * (s.choose (t-w) * s.choose w))
  refine le_trans ?_ (r.trans_eq ?_)
  · exact le_of_eq (by ac_rfl)
  ac_rfl
#print axioms drawing
#print axioms ratio
end Bounds563.Select
