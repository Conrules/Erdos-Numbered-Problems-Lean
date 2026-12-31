import ErdosGraph3.BalancedCubicExpansion

/-!
# Two one-sided estimates for the degree

The lower estimate controls the regular part of the incidence
count. The upper estimate controls the loss from the diagonal.
-/

noncomputable section
namespace Bounds714.Cubic
open Finset Filter Bounds1158.Matrix Real
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d : ℝ}

lemma residual_id (q : y^3 - x^3 = y^2) :
    (3*(y^2-x^2)-2*x-1) * (den y x)^3 = y^2*num y x := by
  calc
    _ = ((3*(y^2-x^2)-2*x)*(den y x)^2 - (den y x)^2)*den y x := by ring
    _ = _ := by
      rw [identity q]
      unfold den num
      linear_combination (2*y^3 + 4*y^2*x + 3*y*x^2 + x^3)*q

lemma lower_term (p : 2 ≤ y) (z : 0 ≤ x) (q : y^3 - x^3 = y^2) :
    10/81 ≤ x*(y^2-x^2-2/3*x-1/3) := by
  obtain ⟨i,j⟩ := prime_expansion p z q
  have f := positive_part (sub_nonneg.mpr i) (show y-x ≤ x by linarith)
  rw [show x+(y-x) = y by ring] at f
  have t : 0 < y := by linarith
  have g : 0 < den y x := by unfold den; positivity
  apply le_of_mul_le_mul_right _ (show 0 < (den y x)^3 by positivity)
  linarith only [f,congrArg (fun u : ℝ => x*u) (residual_id q)]

lemma upper_term (p : 2 ≤ y) (z : 0 ≤ x) (q : y^3 - x^3 = y^2) :
    y^2-1 ≤ x^2+2/3*x := by
  have t : 0 < y := by linarith
  have g : 0 < den y x := by unfold den; positivity
  apply le_of_mul_le_mul_right _ (show 0 < (den y x)^2 by positivity)
  have f := identity q
  unfold den at *
  linarith only [f,show 0 ≤ y^3*x by positivity,show 0 ≤ y^2*x^2 by positivity,
    show 0 ≤ y*x^3 by positivity,show 0 ≤ x^4 by positivity]

#print axioms residual_id
#print axioms lower_term
#print axioms upper_term
end Bounds714.Cubic
