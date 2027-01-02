import ErdosGraph3.LocalFlagLogs

/-!
# An explicit logarithmic correction

The extra cubic factor in the number of available positions
subtracts 3/d from the logarithmic loss in dimension d.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

def scaleFactor := 1 / log 2 + 1

def coeff (d : ℕ) := 4 - 3/(d:ℝ)

def overhead (d : ℕ) := log 131072 + coeff d*log scaleFactor

lemma little_log (s : capacityN d a < n) (r : 1 ≤ log n) :
    log ((a:ℝ)*d+1) ≤ log scaleFactor + log (log n) := by
  have h : 0 < log 2 := log_pos (by norm_num)
  have l := log_N s
  have j := log_nonneg (show 1 ≤ (a:ℝ)*d+1 by simp;positivity)
  have t : (a:ℝ)*d ≤ log n / log 2 := (le_div_iff₀ h).mpr (by linarith only [j,l])
  have v : 0 < log n := zero_lt_one.trans_le r
  have u : 0 < scaleFactor := by unfold scaleFactor;positivity
  rw [← log_mul u.ne' v.ne']
  apply log_le_log (by positivity)
  rw [scaleFactor,add_mul,one_mul,one_div,inv_mul_eq_div]
  exact add_le_add t r

theorem error (h : Fits p q d) (l : 1 ≤ d) (s : capacityN d 1 < n)
    (r : 1 ≤ log n) :
    log (H p q n) ≤ 1/(d:ℝ)*log n + overhead d + coeff d*log (log n) := by
  obtain ⟨a,e,i,u⟩ := bracket l s
  have v : (1:ℝ) ≤ d := by exact_mod_cast l
  have b : 0 < (d:ℝ) := zero_lt_one.trans_le v
  have j : 0 ≤ coeff d := sub_nonneg.mpr ((div_le_iff₀ b).mpr (by linarith only [v]))
  have t := mul_le_mul_of_nonneg_left (little_log i r) j
  have w := mul_lt_mul_of_pos_left (log_N i) (show 0 < 1/(d:ℝ) by positivity)
  have f := log_H h l e (show 1 ≤ n by omega) u
  rw [mul_add,← mul_assoc,← mul_assoc,one_div,mul_comm (d:ℝ)⁻¹ (a:ℝ),inv_mul_cancel_right₀ b.ne'] at w
  unfold overhead
  unfold coeff at t ⊢
  simp only [div_eq_mul_inv] at t ⊢
  linarith only [t,w,f]

#print axioms little_log
#print axioms error
end Bounds667.Flags
