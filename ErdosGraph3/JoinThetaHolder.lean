import ErdosGraph3.ThetaPathLight
import Mathlib.Analysis.Real.Sqrt

/-!
# Cauchy and Hölder estimates with product hypotheses

Using the cube inequality in product form avoids fractional
powers in both the local and global counting arguments.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

variable {ι : Type*} {S : Finset ι} {f a b c : ι → ℝ}

lemma square_sum (u : ∀ i ∈ S, 0 ≤ f i) (v : ∀ i ∈ S, 0 ≤ a i)
    (w : ∀ i ∈ S, 0 ≤ b i) (h : ∀ i ∈ S, f i ^ 2 ≤ a i * b i) :
    (∑ i ∈ S, f i)^2 ≤ (∑ i ∈ S, a i)*(∑ i ∈ S, b i) := by
  have q : ∑ i ∈ S, f i ≤ ∑ i ∈ S, Real.sqrt (a i)*Real.sqrt (b i) := by
    apply sum_le_sum
    intro i hi
    rw [← Real.sqrt_mul (v i hi)]
    exact (Real.le_sqrt (u i hi) (mul_nonneg (v i hi) (w i hi))).mpr (h i hi)
  have e := (pow_le_pow_left₀ (sum_nonneg u) q 2).trans
    (sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (a i)) (fun i => Real.sqrt (b i)))
  rwa [sum_congr rfl (fun i (hi : i ∈ S) => Real.sq_sqrt (v i hi)),
    sum_congr rfl (fun i (hi : i ∈ S) => Real.sq_sqrt (w i hi))] at e

theorem cube_sum (u : ∀ i ∈ S, 0 ≤ f i) (v : ∀ i ∈ S, 0 ≤ a i)
    (w : ∀ i ∈ S, 0 ≤ b i) (z : ∀ i ∈ S, 0 ≤ c i)
    (h : ∀ i ∈ S, f i ^ 3 ≤ a i * b i * c i) :
    (∑ i ∈ S, f i)^3 ≤ (∑ i ∈ S, a i)*(∑ i ∈ S, b i)*(∑ i ∈ S, c i) := by
  let g i := Real.sqrt (a i * b i)
  let k i := Real.sqrt (c i * f i)
  have p (i) (_ : i ∈ S) : 0 ≤ g i := Real.sqrt_nonneg _
  have q (i) (_ : i ∈ S) : 0 ≤ k i := Real.sqrt_nonneg _
  have l := square_sum p v w fun i hi => (Real.sq_sqrt (mul_nonneg (v i hi) (w i hi))).le
  have r := square_sum q z u fun i hi => (Real.sq_sqrt (mul_nonneg (z i hi) (u i hi))).le
  have d : (∑ i ∈ S, f i)^2 ≤ (∑ i ∈ S, g i)*(∑ i ∈ S, k i) := by
    apply square_sum u p q
    intro i hi
    unfold g k
    rw [← Real.sqrt_mul (mul_nonneg (v i hi) (w i hi))]
    apply (Real.le_sqrt (sq_nonneg _) (mul_nonneg (mul_nonneg (v i hi) (w i hi))
      (mul_nonneg (z i hi) (u i hi)))).mpr
    exact (le_of_eq (by ring : (f i ^ 2)^2 = f i ^ 3*f i)).trans
      ((mul_le_mul_of_nonneg_right (h i hi) (u i hi)).trans_eq (by ring))
  rcases (sum_nonneg u).eq_or_lt with e|e
  · rw [← e]
    simpa using mul_nonneg (mul_nonneg (sum_nonneg v) (sum_nonneg w)) (sum_nonneg z)
  apply (mul_le_mul_iff_left₀ e).mp
  have j := pow_le_pow_left₀ (sq_nonneg _) d 2
  rw [mul_pow] at j
  exact (le_of_eq (by ring : (∑ i ∈ S, f i)^3*(∑ i ∈ S, f i) =
    ((∑ i ∈ S, f i)^2)^2)).trans ((j.trans (mul_le_mul l r (sq_nonneg _)
      (mul_nonneg (sum_nonneg v) (sum_nonneg w)))).trans_eq (by ring))

#print axioms square_sum
#print axioms cube_sum
end Bounds766.Join
