import ErdosGraph3.GapOrderRed

/-!
# The multiplicative reserve for long constraints

The logarithm of the ratio (2x+1/2)/(2x) is at least
1/(4x+1). This reserve is available at every edge except
the one whose colour is being chosen.
-/

noncomputable section
namespace RamseyGaps.Orders
open Finset Filter Real
open scoped Classical

variable {k l m n s t N : ℕ} {x y z r : ℝ}

def factor (x : ℝ) := (2*x + 1/2)/(2*x)

lemma log_factor (p : 2 ≤ x) : 1 ≤ (4*x+1) * log (factor x) := by
  have a : 0 < x := by linarith
  have b : 0 < factor x := by unfold factor;positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos b)
    (by positivity : 0 ≤ 4*x+1))
  unfold factor
  rw [inv_div]
  apply le_of_eq
  field_simp
  ring

lemma long_exponent (q : 2 ≤ k) (a : 2 ≤ x)
    (u : ((s:ℝ)+1)*(4*x+1)*log x ≤ k-2) :
    x^((s+1)*k) ≤ (factor x ^ (k.choose 2-1))^2 := by
  have p : 0 < x := by linarith
  have v : 0 < factor x := by unfold factor;positivity
  have l : (0:ℝ) ≤ k-2 := by
    have : (2:ℝ) ≤ k := by exact_mod_cast q
    linarith
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [←pow_mul,Nat.mul_comm (k.choose 2-1),index k q,log_pow,log_pow]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub q,Nat.cast_add,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat]
  apply le_of_mul_le_mul_left _ (show 0 < 4*x+1 by positivity)
  linarith only [mul_le_mul_of_nonneg_right u (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left (log_factor a)
      (mul_nonneg (show 0 ≤ (k:ℝ)+1 by positivity) l),l]
#print axioms log_factor
#print axioms long_exponent
end RamseyGaps.Orders
