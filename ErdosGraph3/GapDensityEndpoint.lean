import ErdosGraph3.GapDensityTenth

/-!
# Counting ratios past the square root of two

At c = √2 the additional factor k in Spencer's lower
bound gives a logarithmic lower bound on the count.
Here all constants and the starting order are explicit.
-/

noncomputable section
namespace RamseyGaps.Density
open Finset SimpleGraph Real Filter
open scoped Classical

variable {V W : Type} {G : SimpleGraph V} {S T B : Finset V}
  {v x y : V} {m n k l r d h N : ℕ} {a b p t u : ℝ}

variable {c C : ℝ}

lemma linear_factor (h : 18 ≤ k) :
    ((k:ℝ)/10) * 2^((k:ℝ)/2) ≤ (diag k:ℝ) := by
  have q : (18:ℝ) ≤ k := by exact_mod_cast h
  have u : 0 < (k:ℝ) := by linarith
  have b := Spencer.affine u (show (0:ℝ) < 3 by norm_num)
  have l : (k:ℝ)/4 ≤ (k:ℝ)-Spencer.correction k := by
    linarith only [b,q,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  have a : 2/5 ≤ √2/exp 1 := by
    rw [le_div_iff₀ (exp_pos 1)]
    have z : (6:ℝ)/5 ≤ √2 := (le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith only [z,exp_one_lt_three]
  have s := Spencer.finite_bound (by omega : 3 ≤ k)
    (Spencer.correction_ge (show (6:ℝ) ≤ k by linarith)) le_rfl
  have t := mul_le_mul a l (by positivity) (by positivity)
  unfold Spencer.scale at s
  linarith only [s,mul_le_mul_of_nonneg_right t (show 0 ≤ (2:ℝ)^((k:ℝ)/2) by positivity)]

theorem at_endpoint (h : 17 ≤ n) :
    log (((n:ℝ)+1)/10) + log 2/2 ≤
      (#(jumps √2 n):ℝ) * (log (576/23) - log √2) := by
  have r := log_le_log (by positivity) (linear_factor (by omega : 18 ≤ n+1))
  rw [log_mul (by positivity) (by positivity),log_rpow (by norm_num),Nat.cast_succ] at r
  have w := accumulate (c := √2) n
  rw [log_sqrt (by norm_num)] at w ⊢
  linarith only [w,r]
#print axioms linear_factor
#print axioms at_endpoint
end RamseyGaps.Density
