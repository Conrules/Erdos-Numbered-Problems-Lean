import ErdosGraph3.BicliqueRowsLocal

/-!
# Moving the lower binomial index

Charge the extra factor at the jth step of the ratio of
binomial coefficients to an exponential with linear exponent.
-/

noncomputable section
namespace Bounds560.Estimate
open Finset Real
open scoped Classical

variable {a b m n k j : ℕ} {t u v r z : ℝ}

def cost (t : ℝ) (j : ℕ) := (j:ℝ)*(j-1)/(4*t)

lemma step (p : 0 < t) (h : t ≤ (k:ℝ)-j) :
    2*(k:ℝ)-j ≤ 2*exp ((j:ℝ)/(2*t))*(k-j) := by
  have g := Real.add_one_le_exp ((j:ℝ)/(2*t))
  have l := mul_le_mul_of_nonneg_right g (le_trans p.le h)
  have v := mul_le_mul_of_nonneg_left h (show 0 ≤ (j:ℝ)/(2*t) by positivity)
  have e : (j:ℝ)/(2*t) * t = (j:ℝ)/2 := by field_simp
  linarith only [l,v,e]

lemma increase (p : 0 < t) (j : ℕ) :
    exp (cost t (j+1)) = exp (cost t j) * exp ((j:ℝ)/(2*t)) := by
  rw [←exp_add]
  unfold cost
  push_cast
  congr 1
  field_simp
  ring

lemma update (h : j ≤ k) :
    (k.choose (j+1):ℝ) * (j+1) = (k.choose j:ℝ) * (k-j) := by
  have e := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq k j)
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] using e
#print axioms step
#print axioms increase
#print axioms update
end Bounds560.Estimate
