import ErdosGraph3.BalancedCubicTranspose
import ErdosGraph3.BalancedGeneral

/-!
# Second-order upper estimates for the three-by-three problem

For the square matrix problem the coefficient of n^(4/3)
is at most one, followed by a negative linear term. The graph
estimate follows by the exact double count at uniformity two.
-/

noncomputable section
namespace Bounds714.Cubic
open Finset Filter Bounds1158.Matrix Real
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d : ℝ}

def ceiling (x : ℝ) := x^5+x^4-2/3*x^3+7/3*x^2

theorem square (h : Free P R C 3 3) (p : 12 ≤ x)
    (s : (#R:ℝ) ≤ x^3) (t : (#C:ℝ) ≤ x^3) :
    (entries P R C:ℝ) ≤ ceiling x := by
  have f : 0 < 2*slope x := by unfold slope centre; nlinarith
  apply le_of_mul_le_mul_left _ f
  refine (rectangle h p s t).trans ?_
  have d : 0 ≤ budget x := by
    unfold budget
    nlinarith only [sq_nonneg (centre x),sq_nonneg x,mul_nonneg (sq_nonneg x) (sub_nonneg.mpr p)]
  have z := mul_le_mul_of_nonneg_right (add_le_add s t) d
  refine z.trans ?_
  unfold budget slope centre ceiling
  linarith only [sq_nonneg x,mul_nonneg (sq_nonneg x) (sub_nonneg.mpr p)]

open Bounds1158

lemma root_ge (i : 1728 ≤ n) : 12 ≤ scale n 3 1 := by
  apply le_of_pow_le_pow_left₀ (show (3 : ℕ) ≠ 0 by decide) (by unfold scale; positivity)
  rw [root n (by decide : 0 < 3)]
  exact_mod_cast (show 12^3 ≤ n by omega)

theorem graph (i : 1728 ≤ n) : 2*(exPair n 3:ℝ) ≤ ceiling (scale n 3 1) := by
  obtain ⟨A,w,h,j⟩ := achieves n 2 (by decide : 0 < 3)
  have b := square (boxes_two h) (root_ge i)
    (by rw [root n (by decide : 0 < 3)]; simp [level])
    (by rw [root n (by decide : 0 < 3)]; simp)
  rw [two_count w,j,equivalent,Nat.cast_mul,Nat.cast_ofNat] at b
  exact b

#print axioms square
#print axioms graph
end Bounds714.Cubic
