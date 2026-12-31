import ErdosGraph3.BalancedCubicSizes

/-!
# Keep the squares of the row and column sums

Apply the estimate in each marked row. The coefficient of
the quadratic allowance is exactly one, so a transposition
will cancel all degree squares.
-/

noncomputable section
namespace Bounds714.Cubic
open Finset Filter Bounds1158.Matrix Real
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d : ℝ}

def slope (x : ℝ) := 2*centre x - (x^2+1)
def budget (x : ℝ) := (centre x)^2 + x^3 - 2/3*x^2

theorem residual (h : Free P R C 2 3) (p : 12 ≤ x) (s : (#R:ℝ) ≤ x^3) :
    (entries P R C:ℝ) ≤ x^2*#C + x^3 - 2/3*x^2 + ((#C:ℝ)-centre x)^2 := by
  have t : 0 < x := by linarith
  rcases le_total (2*(#C:ℝ)) (x^2) with l | l
  · have f := h.base (by decide) t.le s
    norm_num at f
    linarith only [f,small p l]
  · obtain ⟨z,u,w⟩ := tangent h t s
    linarith only [u,s,large p l w]

theorem local_bound (h : Free P R C 3 3) (p : 12 ≤ x) (s : (#R:ℝ) ≤ x^3)
    (u : i ∈ R) :
    ↑(entries P (R.erase i) (row P C i) + #(row P C i)) + slope x * #(row P C i)
      ≤ (#(row P C i):ℝ)^2 + budget x := by
  have w := residual (h.delete u) p
    ((Nat.cast_le.mpr (card_le_card (erase_subset i R))).trans s)
  rw [Nat.cast_add,slope,budget]
  linarith only [w]

theorem total (h : Free P R C 3 3) (p : 12 ≤ x) (s : (#R:ℝ) ≤ x^3) :
    ↑(∑ j ∈ C, (#(col P R j))^2) + slope x * entries P R C ≤
    ↑(∑ i ∈ R, (#(row P C i))^2) + #R*budget x := by
  have u := sum_le_sum (s := R) (fun i hi => local_bound h p s hi)
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul] at u
  rw [square_sum,entries,Nat.cast_sum,Nat.cast_sum,Nat.cast_sum]
  simpa only [Nat.cast_pow] using u

#print axioms residual
#print axioms local_bound
#print axioms total
end Bounds714.Cubic
