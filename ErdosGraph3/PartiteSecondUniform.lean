import ErdosGraph3.PartiteSecondShift

/-!
# A bound with the second coefficient displayed

At uniformity t the factor multiplying 1/x is
(r−1)/(2r^(t−2)). The remainder after this term is bounded
independently of t.
-/

noncomputable section
namespace Bounds1158.Second
open Finset Filter Bounds1158.Matrix Bounds714.Second
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k l : ℕ} {x y z a b c d u v w D M A B L : ℝ}

lemma remaining (h : 0 < n) (p : 2 ≤ r) (l : ℕ) (q : 0 < y)
    (v : y ≤ scale n r 1) (w : scale n r 1 * y * scale n r 2 ≤ (n:ℝ)) :
    bound n r l * scale n r 1 ≤ half r/(r:ℝ)^l + (coefficient r+r)/y := by
  let x := scale n r 1
  have u : 0 < x := scale_pos h _ _
  have t : 1 ≤ (r:ℝ)^l := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ r))
  have g : 0 < (r:ℝ)^l := by linarith
  have i : initial n r/(r:ℝ)^l*x = half r/(r:ℝ)^l + coefficient r/(x*(r:ℝ)^l) := by
    unfold initial x
    have := scale_pos h r 1
    field_simp
  have f := div_le_div_of_nonneg_left (coefficient_nonneg r) q
    (v.trans (le_mul_of_one_le_right u.le t))
  have b := shift_small h q w
  have d : 0 ≤ ((r:ℝ)^l)⁻¹ * (steady n r*x) :=
    mul_nonneg (by positivity) (mul_nonneg (steady_nonneg _ _) u.le)
  rw [bound,add_mul,i,add_div (coefficient r)]
  unfold x at *
  linarith only [d,b,f]

def second (t r : ℕ) := ((r:ℝ)-1)/(2*(r:ℝ)^(t-2))

theorem uniform_remainder (h : 0 < n) (p : 2 ≤ r) (j : 2 ≤ t)
    (q : 0 < y) (v : y ≤ scale n r 1) (w : scale n r 1 * y * scale n r 2 ≤ (n:ℝ)) :
    (t.factorial:ℝ)*boxNumber n t r ≤
      (1 + (second t r + (coefficient r+r)/y)/scale n r 1)*(n:ℝ)^(target t r) := by
  have a : half r/(r:ℝ)^(t-2) = second t r := by
    rw [half,second]
    ring
  have b := remaining h p (t-2) q v w
  rw [a] at b
  refine (finite_upper h p j).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact add_le_add le_rfl ((le_div_iff₀ (scale_pos h r 1)).mpr b)

#print axioms remaining
#print axioms uniform_remainder
end Bounds1158.Second
