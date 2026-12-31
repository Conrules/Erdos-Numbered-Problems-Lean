import ErdosGraph3.BicliqueCodeSquare

/-!
# A third moment inequality for binary rows

The cube dominates the first moment multiplied by the
number of coordinates, after summation over ordered pairs.
This follows by weighting rows by each column in turn.
-/

noncomputable section
namespace Bounds560.Code
open Finset Real
open scoped Classical

variable {V W : Type} {X H : Finset V} {Y : Finset W} {v : V → W → ℝ}
  {x y : V} {i j : W} {a b c d t u r p q z : ℝ}

lemma third (s : Signs v) (X : Finset V) (Y : Finset W) :
    (#Y:ℝ) * (∑ x ∈ X, ∑ y ∈ X, dot Y v x y) ≤
      ∑ x ∈ X, ∑ y ∈ X, dot Y v x y ^ 3 := by
  have l := gram X Y v (fun _ => 1)
  simp only [one_mul] at l
  rw [l,mul_sum]
  simp only [show ∀ z : ℝ, z^3 = z^2*z from fun _ => pow_succ _ 2]
  rw [columns X Y v (fun x y => dot Y v x y ^ 2)]
  refine sum_le_sum fun i _ => ?_
  refine (weighted_square s X Y (fun x => v x i)).trans_eq ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
#print axioms third
end Bounds560.Code
