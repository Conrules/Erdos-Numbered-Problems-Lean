import ErdosGraph3.BalancedSecondTangent

/-!
# Sum the local inequalities over all rows

In the two-by-r problem the factorial moment is at most
the falling factorial of the width. A row budget B may
exceed the actual number of rows.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

lemma combined (f : Free P R C 2 r) (h : 1 ≤ r)
    (p : 0 < b) (g : 0 ≤ gap r b)
    (d : (#R:ℝ) ≤ B) (e : (#C:ℝ)^r ≤ B*b^r) :
    gap r b * ((entries P R C:ℝ) - B*b) ≤ B*half r*b := by
  have u : ∑ i ∈ R, (↑((#(row P C i)).descFactorial r):ℝ) ≤ ((#C).descFactorial r:ℝ) := by
    have s := Nat.mul_le_mul_left r.factorial f.moment
    rw [Finset.mul_sum] at s
    simp only [Nat.descFactorial_eq_factorial_mul_choose]
    exact_mod_cast s
  have t : (1:ℝ) ≤ r := by exact_mod_cast h
  have l := sum_le_sum (s := R) (fun i _ => local_tangent h p.le g #(row P C i))
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul] at l
  apply solve_gap h p
  rw [entries,Nat.cast_sum]
  refine l.trans (add_le_add (mul_le_mul_of_nonneg_left
    (u.trans ((desc_upper _ _).trans e)) p.le) (mul_le_mul_of_nonneg_right d ?_))
  exact mul_nonneg (add_nonneg (half_nonneg h) (mul_nonneg g (sub_nonneg.mpr t)))
    (by positivity)

lemma gap_cost (h : 1 ≤ r) (t : 0 < x)
    (i : 4*(r:ℝ)^2 ≤ x) (j : x/2 ≤ b) :
    half r*b ≤ gap r b*(half r+4*(r:ℝ)^3/x) := by
  have z : (1:ℝ) ≤ r := by exact_mod_cast h
  have u : half r*(b-gap r b) ≤ (r:ℝ)^3 := by
    rw [gap,sub_sub_cancel]
    have q := mul_le_mul (half_le r) (half_le r) (half_nonneg h) (Nat.cast_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left q (sub_nonneg.mpr z),sq_nonneg (r:ℝ)]
  have v := mul_le_mul_of_nonneg_right (margin h i j) (show 0 ≤ 4*(r:ℝ)^3/x by positivity)
  have w : x/4*(4*(r:ℝ)^3/x) = (r:ℝ)^3 := by field_simp
  linarith only [v,u,w]

#print axioms combined
#print axioms gap_cost
end Bounds714.Second
