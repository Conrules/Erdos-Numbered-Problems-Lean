import ErdosGraph3.PartiteSecondSquare

/-!
# The improved starting error for r ≥ 3

Normalize the new matrix inequality using the same scale
as the link recurrence. The main error is (r−1)/(2x) for
x = n^(1/r).
-/

noncomputable section
namespace Bounds1158.Second
open Finset Filter Bounds1158.Matrix Bounds714.Second
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k l : ℕ} {x y z a b c d u v w D M A B L : ℝ}

lemma normalize_two (p : 3 ≤ r) (u : 0 < x) (e : x^r = (n:ℝ))
    (b : 2*(boxNumber n 2 r:ℝ) ≤
      x^r*(x^(r-1)+half r*x^(r-2)+constant r*x^(r-3))) :
    mass n 2 (boxNumber n 2 r)*x ≤ 1 + (half r/x + constant r/x^2) := by
  rw [mass,Nat.factorial_two,Nat.cast_ofNat,← e]
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right b
    (by positivity : 0 ≤ (x^r)^2)) u.le).trans_eq ?_
  have y : x^r = x^(r-3)*x^3 := by rw [← pow_add,Nat.sub_add_cancel p]
  have i : x^(r-1) = x^(r-3)*x^2 := by rw [← pow_add,show r-3+2=r-1 by omega]
  have j : x^(r-2) = x^(r-3)*x := by rw [← pow_succ,show r-3+1=r-2 by omega]
  rw [y,i,j]
  field_simp
  ring

lemma seed_large (h : 0 < n) (p : 3 ≤ r)
    (l : 4*(r:ℝ)^2 ≤ scale n r 1) :
    mass n 2 (boxNumber n 2 r)*scale n r 1 ≤
      1 + (half r/scale n r 1 + constant r/(scale n r 1)^2) := by
  have e := root n (by omega : 0 < r)
  obtain ⟨A,w,f,j⟩ := achieves n 2 (by omega : 0 < r)
  have b := Bounds714.Second.square (boxes_two f) p l (by rw [e]; simp [level]) (by rw [e]; simp)
  rw [two_count w,j,Nat.cast_mul,Nat.cast_ofNat] at b
  exact normalize_two p (scale_pos h _ _) e b

#print axioms normalize_two
#print axioms seed_large
end Bounds1158.Second
