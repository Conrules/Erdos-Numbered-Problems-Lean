import ErdosGraph3.BicliqueMatrixPair
import ErdosGraph3.BicliqueEstimateRatio

/-!
# Sufficient conditions for a monochromatic rectangle

Use the exponential binomial comparison, leaving the choice
of host dimensions as a parameter.
-/

noncomputable section
namespace Bounds560.Matrix
open Finset Real Bounds560.Rows
open scoped Classical

variable {V W : Type} {X H : Finset V} {Y T : Finset W} {A : V → W → Prop}
  {x y : V} {i j : W} {t u r z : ℝ} {a b m n k : ℕ}

lemma allowance (a : 8 ≤ r) (d : 0 < denom k m) (p : m ≤ k)
    (w : (m:ℝ)*(m-1) ≤ 4*((k:ℝ)-m+1))
    (u : (#Y:ℝ) * (k.choose m:ℝ) * denom k m ≤ 4 * ((2*k).choose m:ℝ) * budget k m r)
    (s : budget k m r ≤ denom k m * z) :
    (#Y:ℝ) ≤ 2^(m+2) * exp 1 * z := by
  have e : 0 < (k.choose m:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos p)
  have f : 0 < r := by linarith
  have j := (scale a).1
  have v : 0 ≤ budget k m r := by
    have l : 0 ≤ 2*(k:ℝ)-m := by
      linarith only [Nat.cast_nonneg (α := ℝ) k,(show (m:ℝ) ≤ k from Nat.cast_le.mpr p)]
    unfold budget
    positivity
  have t := (u.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Estimate.ratio_exp p w) (by norm_num)) v)).trans
      (mul_le_mul_of_nonneg_left s (by positivity))
  apply le_of_mul_le_mul_right _ (mul_pos e d)
  rw [pow_add]
  linarith only [t]

theorem force (A : V → W → Prop) (a : 8 ≤ r) (e : #X = 2*k) (b : (n:ℝ) ≤ r^4)
    (d : 0 < denom k m) (p : m ≤ k) (w : (m:ℝ)*(m-1) ≤ 4*((k:ℝ)-m+1))
    (s : budget k m r ≤ denom k m * z) (l : 2^(m+2) * exp 1 * z < (#Y:ℝ)) :
    rectangle A X Y (m+2) n ∨ rectangle (flip A) X Y (m+2) n := by
  by_contra! g
  exact l.not_ge (allowance a d p w (two_colours a b e d.le g.1 g.2) s)
#print axioms allowance
#print axioms force
end Bounds560.Matrix
