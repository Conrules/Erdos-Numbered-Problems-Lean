import ErdosGraph3.BookDegreeTangent
import ErdosGraph3.TrianglePotentialIncrement

/-!
# An explicit logarithmic bound

After the transition, (d−r) f(r,d) gains at least 1/(d+1) at each step.
-/

noncomputable section
namespace Bounds159.Weight
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S T P Q : Finset V}
  {x y z : V} {k m n d a b r t : ℕ}

lemma increment (p : r ≤ n) :
    (n-r:ℝ)*f r n + 1/(n+2:ℝ) ≤ (n+1-r:ℝ)*f r (n+1) := by
  have b : 1 ≤ (n+2:ℝ)*f r n := by linarith only [unit r n,positive r n]
  have q := step r (n+1)
  rw [Nat.add_sub_cancel] at q
  rw [add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (den_pos r (n+1))
  simp only [den,excess_eq (show r ≤ n+1 by omega),Nat.cast_add,Nat.cast_one] at q ⊢
  linear_combination -(n+1-r:ℝ)*(n+2)*q + (r+1:ℝ)*b

theorem logarithm (p : r ≤ d) :
    log (d+2:ℝ) - log (r+2:ℝ) ≤ ((d:ℝ)-r)*f r d := by
  induction d, p using Nat.le_induction with
  | base => simp
  | succ d u ih =>
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [ih,increment u,Bounds544.Shearer.log_increment d]

theorem shifted (p : r ≤ d) :
    log ((d+2:ℝ)/(r+2)) ≤ excess r d * f r d := by
  rw [log_div (by positivity) (by positivity),excess_eq p]
  exact logarithm p

#print axioms increment
#print axioms logarithm
#print axioms shifted
end Bounds159.Weight
