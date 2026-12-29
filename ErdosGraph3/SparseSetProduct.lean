import ErdosGraph3.SparseSetWeights

/-!
# A finite product inequality

If the sum of the deficits is small then the product is at
least exp(−L/2). In the complementary case the deficits alone
pay for L. The bound holds for real L≥0.
-/

noncomputable section
namespace Bounds766.Occupancy
open Finset
open scoped Classical

variable {X : Type*} {U S I A B P : Finset X}
  {H T : Finset (Finset X)} {v u x y : X} {R : ℕ} {δ L : ℝ}

lemma factor_exp {x : ℝ} (h : 1/4 ≤ x) (t : x ≤ 1) :
    Real.exp (-(4*(1-x))) ≤ x := by
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have w := Real.add_one_le_exp (4*(1-x))
  nlinarith only [mul_le_mul_of_nonneg_right w (show 0 ≤ x by linarith),
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr t)]

theorem prod_exp (T : Finset X) (f : X → ℝ)
    (w : ∀ x ∈ T, 1/4 ≤ f x ∧ f x ≤ 1) :
    Real.exp (-(4*∑ x ∈ T, (1-f x))) ≤ ∏ x ∈ T, f x := by
  rw [Finset.mul_sum,← sum_neg_distrib,Real.exp_sum]
  exact prod_le_prod (fun _ _ => (Real.exp_pos _).le)
    (fun x h => factor_exp (w x h).1 (w x h).2)

theorem product_budget (e : Real.exp (-L) = δ)
    (T : Finset X) (f : X → ℝ) (w : ∀ x ∈ T, 1/4 ≤ f x ∧ f x ≤ 1) :
    L*δ ≤ 2*(∏ x ∈ T, f x) + 8*δ*(∑ x ∈ T, (1-f x)) := by
  have p : 0 < δ := (Real.exp_pos _).trans_eq e
  have h := prod_exp T f w
  have z := sum_nonneg (s := T) (fun x hx => sub_nonneg.mpr (w x hx).2)
  rcases le_total L (8*∑ x ∈ T, (1-f x)) with u|u
  · linarith only [mul_le_mul_of_nonneg_left u p.le,(Real.exp_pos _).le.trans h]
  have a : Real.exp (L/2) * δ ≤ ∏ x ∈ T, f x := by
    rw [← e,← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith only [u])).trans h
  have g : L ≤ 2*Real.exp (L/2) := by linarith [Real.add_one_le_exp (L/2)]
  linarith only [mul_le_mul_of_nonneg_right g p.le,a,mul_nonneg p.le z]

#print axioms factor_exp
#print axioms prod_exp
#print axioms product_budget
end Bounds766.Occupancy
