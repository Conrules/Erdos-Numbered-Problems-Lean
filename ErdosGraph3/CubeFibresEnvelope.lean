import ErdosGraph3.CubeFibresConvex

/-!
# A uniform upper envelope for both terms

Complete the square in the deviation of the replacement
proportion from its optimum. The total gain from adjusting
the proportion is at most N/256 beyond the first two terms.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

open Real
variable {r s x y a b d t R P N E : ℝ}

lemma slope_gain (z : ℝ) : slope*z ≤ z^2+1/64 := by
  linarith only [sq_nonneg (z-slope/2),pow_le_pow_left₀ slope_range.1 slope_range.2 2]

lemma bound_polynomial (p : 1 ≤ P) (h : 0 ≤ r) (sz : N = (2+r)*P^4)
    (e : 2*E ≤ (4+4*r-r^2)*P^6+r*(1-r)*P^5) :
    E ≤ lead*N*√N + nextTerm*N*√(√N) + N/256 := by
  obtain ⟨a,b⟩ := order_roots h p sz
  have z : 0 ≤ P := by linarith
  have i := mul_le_mul_of_nonneg_right (main_envelope h) (pow_nonneg z 6)
  have j := mul_le_mul_of_nonneg_right (second_envelope h) (pow_nonneg z 5)
  have k := mul_le_mul_of_nonneg_right (slope_gain ((r-alpha)*P)) (pow_nonneg z 4)
  rw [b,a,sz]
  linarith only [i,j,k,e,mul_nonneg h (pow_nonneg z 4)]

theorem envelope (p : 1 ≤ P) (h : 0 ≤ s) (sz : N = 2*P^4+s)
    (e : P^3*(2*E)+(P+1)*s^2 ≤ P^3*(4*P^6+4*s*P^2)+P^4*s) :
    E ≤ lead*N*√N + nextTerm*N*√(√N) + N/256 := by
  let r := s/P^4
  have a : 0 < P := by linarith
  have w : 0 ≤ r := div_nonneg h (by positivity)
  have t : s = r*P^4 := (div_mul_cancel₀ _ (by positivity : P^4 ≠ 0)).symm
  rw [t] at sz e
  apply bound_polynomial p w (by linarith only [sz])
  apply le_of_mul_le_mul_left _ (show 0 < P^3 by positivity)
  linarith only [e]

#print axioms slope_gain
#print axioms bound_polynomial
#print axioms envelope
end Bounds576
