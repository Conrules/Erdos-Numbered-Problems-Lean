import ErdosGraph3.GapTraceEntropy

/-!
# From restricted degrees to an order bound

The trace incidence count transfers the degree bound
back to the full host. The numerical choice p = 1/23
gives an exponent strictly below log(2)/2 for maximum
closed degree at most one twenty-fourth of the order.
-/

noncomputable section
namespace RamseyGaps.Trace
open Finset SimpleGraph Real
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

theorem log_size (g : Avoid G S k k) (i : S.Nonempty)
    (q : 0 < p) (r : p ≤ 1) (z : 0 ≤ a)
    (h : ∀ x ∈ S, (#(ball G S x):ℝ) ≤ a * #S) :
    log #S ≤ 2*k * (log (1+p) - a*log p) := by
  obtain ⟨B,s,l,e⟩ := best g q r
  have u : 0 < (#S:ℝ) := Nat.cast_pos.mpr (card_pos.mpr i)
  have v : ∑ x ∈ S, (#(ball G B x):ℝ) ≤ (k:ℝ)*(a * #S) := by
    rw [← Nat.cast_sum,total,Nat.cast_sum]
    refine (sum_le_sum fun x j => h x (s j)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr l) (by positivity)
  have m := mul_le_mul_of_nonpos_right v (show 2*log p ≤ 0 by
    linarith only [log_nonpos q.le r])
  apply le_of_mul_le_mul_left _ u
  linarith only [m,entropy i q e]

lemma numeric : 2*(log (1+1/23) - (1/24)*log (1/23)) < log 2 / 2 := by
  have n : (24/23:ℝ)^24*23 < 2^6 := by norm_num
  have l := log_lt_log (by positivity) n
  rw [log_mul (by positivity) (by norm_num),log_pow,log_pow] at l
  rw [show (1:ℝ)+1/23 = 24/23 by norm_num,one_div (23:ℝ),log_inv]
  push_cast at l
  linarith only [l]
#print axioms log_size
#print axioms numeric
end RamseyGaps.Trace
