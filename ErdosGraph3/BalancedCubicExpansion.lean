import ErdosGraph3.NormPairThree

/-!
# Comparison between a prime and the cube root of the order

Write x³=p³−p². Two applications of the difference of
cubes give a rational formula for p²−x²−2x/3. A polynomial
inequality will retain one more term than the linear error.
-/

noncomputable section
namespace Bounds714.Cubic
open Finset Filter Bounds1158.Matrix Real
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d : ℝ}

def den (y x : ℝ) := y^2 + y*x + x^2
def num (y x : ℝ) := 2*y^3 + 4*y^2*x + 3*y*x^2 + x^3

lemma identity (q : y^3 - x^3 = y^2) :
    (3*(y^2-x^2)-2*x) * (den y x)^2 = y^2*(3*y^2+4*y*x+2*x^2) := by
  unfold den
  linear_combination (3*(y+x)*(y^2+y*x+x^2)+(3*y^2+4*y*x+2*x^2))*q

lemma positive_part (u : 0 ≤ a) (p : a ≤ x) :
    10*(den (x+a) x)^3 ≤ 27*x*(x+a)^2*num (x+a) x := by
  have z := u.trans p
  have f := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u p 2)
    (show 0 ≤ x*a^3 by positivity)
  have g := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u p 3) (show 0 ≤ a^3 by positivity)
  unfold den num
  linarith only [g,f,show 0 ≤ x^5*a by positivity,show 0 ≤ x^4*a^2 by positivity,
    show 0 ≤ x^3*a^3 by positivity,show 0 ≤ x^2*a^4 by positivity]

lemma prime_expansion (p : 2 ≤ y) (z : 0 ≤ x) (q : y^3 - x^3 = y^2) :
    x ≤ y ∧ y ≤ x+1/2 := by
  have t : 0 < y := by linarith
  constructor
  · exact le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) t.le (by linarith [sq_nonneg y])
  · suffices y-1/2 ≤ x by linarith
    apply le_of_pow_le_pow_left₀ (show (3:ℕ) ≠ 0 by decide) z
    nlinarith only [q,p,mul_nonneg t.le (sub_nonneg.mpr p)]

#print axioms identity
#print axioms positive_part
#print axioms prime_expansion
end Bounds714.Cubic
