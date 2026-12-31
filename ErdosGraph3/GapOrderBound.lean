import ErdosGraph3.GapOrderFactor
import ErdosGraph3.GapOrderCount

/-!
# A uniform elementary lower bound for R(s,k)

For s ≥ 3 and real x ≥ 2, the condition
(s+1)(4x+1) log x ≤ k−2 gives R(s,k)² > x^(s+1).
We use this quantitative form to bound short intervals
of consecutive diagonal Ramsey numbers.
-/

noncomputable section
namespace RamseyGaps.Orders
open Finset Filter Real
open scoped Classical

variable {k l m n s t N : ℕ} {x y z r : ℝ}

lemma blue (p : 3 ≤ s) (q : 2 ≤ k) (a : 2 ≤ x)
    (l : (N:ℝ)^2 ≤ x^(s+1)) (u : ((s:ℝ)+1)*(4*x+1)*log x ≤ k-2) :
    4*((N-2).choose (k-2):ℝ)*(2*x)^(k.choose 2) ≤ (2*x+1/2)^(k.choose 2-1) := by
  have t : 0 < x := by linarith
  have j : 0 < factor x := by unfold factor;positivity
  have v := (sq_le_sq₀ (by positivity) (by positivity)).mp
    ((blue_count p q a l).trans (long_exponent q a u))
  rw [factor,div_pow,le_div_iff₀ (by positivity)] at v
  rw [mul_assoc _ (2*x),←pow_succ',Nat.sub_add_cancel (Nat.choose_pos q)] at v
  exact v

theorem pair_bound (p : 3 ≤ s) (q : 2 ≤ k) (a : 2 ≤ x)
    (u : ((s:ℝ)+1)*(4*x+1)*log x ≤ k-2) :
    x^(s+1) < (R s k:ℝ)^2 := by
  by_contra! h
  have t := Biased.off_diagonal (by omega : 2 ≤ s) q
    (by linarith : 0 ≤ 2*x) (red p a h) (blue p q a h u)
  exact (Nat.lt_irrefl _) t
#print axioms blue
#print axioms pair_bound
end RamseyGaps.Orders
