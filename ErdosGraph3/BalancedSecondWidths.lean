import ErdosGraph3.BalancedSecondPotential

/-!
# Two estimates for the induction base

The sharper estimate needs width at least x²/2. For
narrower rectangles the uncentred estimate still applies.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

lemma reference (u : 0 < x) (m E r : ℕ) :
    x*(density x r 2 E - width x 2 m) = (E:ℝ)/x^r - (m:ℝ)/x := by
  rw [density,width,show 2-1 = (1:ℕ) by rfl,pow_one]
  field_simp

lemma broad (f : Free P R C 2 r) (h : 1 ≤ r) (u : 0 < x)
    (d : (#R:ℝ) ≤ x^r) (i : 4*(r:ℝ)^2 ≤ x) (j : x/2 ≤ (#C:ℝ)/x) :
    (entries P R C:ℝ)/x^r - (#C:ℝ)/x ≤ half r + 4*(r:ℝ)^3/x := by
  let b := (#C:ℝ)/x
  have p : 0 < b := lt_of_lt_of_le (by positivity : 0 < x/2) j
  have g : 0 < gap r b := lt_of_lt_of_le (by positivity : 0 < x/4) (margin h i j)
  have e : (#C:ℝ)^r ≤ x^r*b^r := by
    rw [← mul_pow,show x*b = #C from mul_div_cancel₀ _ u.ne']
  have z := combined f h p g.le d e
  have c := mul_le_mul_of_nonneg_left (gap_cost h u i j) (show 0 ≤ x^r by positivity)
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ g
  unfold b at *
  linarith only [z,c]

lemma narrow (f : Free P R C 2 r) (h : 1 ≤ r) (u : 0 < x)
    (d : (#R:ℝ) ≤ x^r) :
    (entries P R C:ℝ)/x^r - (#C:ℝ)/x ≤ (r:ℝ)-1 := by
  have z := f.base h u.le d
  rw [Nat.cast_sub h,Nat.cast_one] at z
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  have e : (#C:ℝ)/x*x^r = x^(r-1)*#C := by
    rw [show x^r = x*x^(r-1) by rw [← pow_succ',Nat.sub_add_cancel h]]
    field_simp
  linarith only [z,e]

#print axioms reference
#print axioms broad
#print axioms narrow
end Bounds714.Second
