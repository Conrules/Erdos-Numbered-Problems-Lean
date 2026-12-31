import ErdosGraph3.GapDensityStart

/-!
# Counting the steps above a prescribed factor

At an exceptional step use the upper ratio 576/23,
and at every other step use the chosen threshold c.
Sum logarithmic increments from the first order.
-/

noncomputable section
namespace RamseyGaps.Density
open Finset SimpleGraph Real Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

variable {c C : ℝ}

/-- Index i in this set corresponds to the step from i+1 to i+2. -/
def jumps (c : ℝ) (n : ℕ) :=
  (range n).filter fun i => c * (diag (i+1):ℝ) < diag (i+2)

lemma pos (n : ℕ) : (0:ℝ) < diag (n+1) := by
  exact_mod_cast positive n n

lemma upper_step (n : ℕ) :
    log (diag (n+2)) - log (diag (n+1)) < log (576/23) := by
  rw [←log_div (pos (n+1)).ne' (pos n).ne']
  apply log_lt_log (div_pos (pos (n+1)) (pos n))
  rw [div_lt_div_iff₀ (pos n) (by norm_num),mul_comm _ (23:ℝ)]
  exact_mod_cast Trace.diagonal_ratio (k := n+1) (by omega)

lemma increment (n : ℕ) :
    log (diag (n+2)) - log (diag (n+1)) ≤ log c +
      if c * (diag (n+1):ℝ) < diag (n+2) then log (576/23) - log c else 0 := by
  split
  · linarith only [upper_step n]
  rename_i l
  rw [add_zero,←log_div (pos (n+1)).ne' (pos n).ne']
  exact log_le_log (div_pos (pos (n+1)) (pos n)) ((div_le_iff₀ (pos n)).mpr (le_of_not_gt l))

lemma accumulate (n : ℕ) :
    log (diag (n+1)) ≤ n * log c + (#(jumps c n):ℝ) * (log (576/23) - log c) := by
  have l := sum_le_sum (s := range n) (fun i _ => increment (c := c) i)
  change (∑ i ∈ range n, (log (diag (i+1+1)) - log (diag (i+1)))) ≤ _ at l
  rw [sum_range_sub (fun i => log (diag (i+1))),zero_add,initial,Nat.cast_one,log_one,
    sub_zero,sum_add_distrib,← sum_filter,sum_const,card_range,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at l
  exact l
#print axioms upper_step
#print axioms increment
#print axioms accumulate
end RamseyGaps.Density
