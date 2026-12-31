import ErdosGraph3.BicliqueCodePolynomial

/-!
# Choosing the polynomial near the square-root scale

Here n = r^4. For lengths t between 4n−8r³ and 5n,
use threshold 2r²−8r and a double root at −2r².
Keep polynomial estimates explicit in r.
-/

noncomputable section
namespace Bounds560.Code
open Finset Real
open scoped Classical

variable {V W : Type} {X H : Finset V} {Y : Finset W} {v : V → W → ℝ}
  {x y : V} {i j : W} {a b c d t u r p q z : ℝ}

def shift (r : ℝ) := 2*r^2

def limit (r : ℝ) := 2*r^2 - 8*r

lemma coefficient (a : 8 ≤ r) (l : 4*r^4 - 8*r^3 ≤ t) :
    0 ≤ 2*shift r-limit r ∧ 0 ≤ t + ((shift r)^2-2*(shift r)*(limit r)) ∧
    32*r^5 ≤ (2*shift r-limit r)*t - limit r*(shift r)^2 := by
  have u : 0 < r := by linarith
  have p : 0 ≤ 2*shift r-limit r := by
    unfold shift limit
    linarith only [a,sq_nonneg r]
  refine ⟨p,?_,?_⟩
  · unfold shift limit
    linarith only [l,pow_nonneg u.le 3]
  have g := mul_le_mul_of_nonneg_left l p
  unfold shift limit at g ⊢
  linarith only [g,mul_le_mul_of_nonneg_right a (pow_nonneg u.le 4),pow_nonneg u.le 4]

lemma diagonal (a : 8 ≤ r) (z : 0 ≤ t) (h : t ≤ 5*r^4) :
    poly (shift r) (limit r) t ≤ 180*r^12 := by
  have u : 0 < r := by linarith
  have b : 2 ≤ r^2 := by nlinarith
  have l : 0 ≤ limit r := by unfold limit;nlinarith
  have j : t + shift r ≤ 6*r^4 := by
    unfold shift
    linarith only [h,mul_le_mul_of_nonneg_left b (sq_nonneg r)]
  rw [poly]
  refine le_trans ?_ (le_of_eq (show 5*r^4 * (6*r^4)^2 = 180*r^12 by ring))
  have v : 0 ≤ shift r := by unfold shift;positivity
  exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) j 2)
    (sq_nonneg _) (by positivity)
#print axioms coefficient
#print axioms diagonal
end Bounds560.Code
