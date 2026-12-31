import ErdosGraph3.CubeFibresTangent

/-!
# Comparing the finite polynomial with both main terms

The even integer t lies within two of αp from below.
Both rounding errors and the lost loops together cost at
most three times the order.
-/

noncomputable section
namespace Bounds576
open Finset SimpleGraph Bounds567.Cube
open scoped Classical

open Real
variable {r s x y a b d t R P N E : ℝ}

lemma order_roots (h : 0 ≤ r) (p : 1 ≤ P) (sz : N = (2+r)*P^4) :
    √N = √(2+r)*P^2 ∧ √(√N) = √(√(2+r))*P := by
  have u : 0 ≤ P := by linarith
  have d : √N = √(2+r)*P^2 := by
    rw [sz,sqrt_mul (by positivity),show P^4 = (P^2)^2 by ring,sqrt_sq (sq_nonneg _)]
  exact ⟨d,by rw [d,sqrt_mul (by positivity),sqrt_sq u]⟩

lemma combine (h : 0 ≤ r) (p : 1 ≤ P) (lo : r ≤ alpha) (hi : (alpha-r)*P ≤ 2)
    (sz : N = (2+r)*P^4)
    (f : (4+4*r-r^2)*P^6 + r*(1-r)*P^5 ≤ 2*E + 2*P^2) :
    lead*N*√N + nextTerm*N*√(√N) ≤ E+3*N := by
  obtain ⟨u,v⟩ := order_roots h p sz
  rw [v,u,sz]
  linarith only [rounded_main h p lo hi,rounded_next h p lo hi,f,
    pow_le_pow_right₀ p (by decide : 2 ≤ 4),mul_nonneg h (show 0 ≤ P^4 by positivity)]

lemma compare (p : 1 ≤ P) (z : 0 ≤ t) (u : t ≤ alpha*P) (v : alpha*P ≤ t+2)
    (sz : N = 2*P^4+t*P^3)
    (g : 4*P^6+4*t*P^5+t*P^4 ≤ 2*E+2*P^2+t^2*P^3*(P+1)) :
    lead*N*√N + nextTerm*N*√(√N) ≤ E+3*N := by
  have b : 0 < P := by linarith
  let r := t/P
  have e : t = r*P := (div_mul_cancel₀ _ b.ne').symm
  have h : 0 ≤ r := div_nonneg z b.le
  have l : r ≤ alpha := (div_le_iff₀ b).mpr u
  have m : (alpha-r)*P ≤ 2 := by linarith only [e,v]
  rw [e] at sz g
  exact combine h p l m (by linarith only [sz]) (by linarith only [g])

#print axioms order_roots
#print axioms combine
#print axioms compare
end Bounds576
