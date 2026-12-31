import ErdosGraph3.PartiteSecondQuadratic

/-!
# An explicit correction for r = 2

The quadratic inequality yields an upper bound with
linear coefficient 1/2 and a negative square-root term
in the count of ordered edges.
-/

noncomputable section
namespace Bounds1158.Second
open Finset Filter Bounds1158.Matrix Bounds714.Second
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k l : ℕ} {x y z a b c d u v w D M A B L : ℝ}

lemma improve_square (p : 0 < x) (s : x^2 = (n:ℝ))
    (z : a^2 ≤ (n:ℝ)*(a+(n:ℝ)*(n-1:ℝ))) :
    a ≤ (n:ℝ)*(x+1/2)-3/8*x := by
  rw [← s] at z ⊢
  apply le_of_mul_le_mul_left _ (show 0 < x^3 by positivity)
  linarith only [z,sq_nonneg (a-x^2*(x+1/2))]

theorem square_two (h : 0 < n) :
    2*(boxNumber n 2 2:ℝ) ≤ (n:ℝ)*(scale n 2 1+1/2) - 3/8*scale n 2 1 :=
  improve_square (scale_pos h 2 1) (root n (by decide)) (pair_two n)

lemma seed_two (h : 0 < n) :
    mass n 2 (boxNumber n 2 2) * scale n 2 1 ≤ 1 + (1/2)/scale n 2 1 := by
  let x := scale n 2 1
  have p : 0 < x := scale_pos h _ _
  have a : 2*(boxNumber n 2 2:ℝ) ≤ (n:ℝ)*(x+1/2) :=
    (square_two h).trans (sub_le_self _ (by positivity))
  rw [mass,Nat.factorial_two,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right a
    (by positivity : 0 ≤ (n:ℝ)^2)) p.le).trans_eq ?_
  rw [← root n (by decide : 0 < 2)]
  change (x^2*(x+1/2)/((x^2)^2))*x = 1+(1/2)/x
  field_simp

#print axioms improve_square
#print axioms square_two
#print axioms seed_two
end Bounds1158.Second
