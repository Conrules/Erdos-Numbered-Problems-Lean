import ErdosGraph3.LocalFlagError
import ErdosGraph3.LocalFlagLower

/-!
# The upper exponent and a criterion for convergence

If the Turán construction applies and the triangular
lower bound meets it, the entire logarithmic ratio converges.
-/

noncomputable section
namespace Bounds667.Flags
open Finset SimpleGraph Real
open scoped Classical

open RamseyGaps RamseyGaps.Trace Filter
open Bounds544.Shearer (deg deg_add)
variable {V : Type} {G : SimpleGraph V} {S A T : Finset V}
  {x y : V} {p q k m a n t d r b : ℕ}

open Bounds627.Scale (logs loglog)
open scoped Topology

def envelope (d n : ℕ) :=
  1/(d:ℝ) + overhead d/log n + coeff d*(log (log n)/log n)

lemma right_limit (d : ℕ) :
    Tendsto (envelope d) atTop (𝓝 (1/(d:ℝ))) := by
  unfold envelope
  simpa only [Pi.inv_apply,div_eq_mul_inv,mul_zero,add_zero] using
    (((logs.inv_tendsto_atTop.const_mul (overhead d)).const_add (1/(d:ℝ))).add
      (loglog.const_mul (coeff d)))

theorem upper_ratio (h : Fits p q d) (l : 1 ≤ d) :
    ∀ᶠ n in atTop, ratio p q n ≤ envelope d n := by
  filter_upwards [eventually_gt_atTop (capacityN d 1),logs.eventually_ge_atTop 1] with n s r
  have v : 0 < log n := zero_lt_one.trans_le r
  rw [ratio,envelope,div_le_iff₀ v,add_mul,add_mul,div_mul_cancel₀ _ v.ne',
    mul_assoc (coeff d),div_mul_cancel₀ _ v.ne']
  exact error h l s r

theorem upper (h : Fits p q d) (l : 1 ≤ d) : c p q ≤ 1/(d:ℝ) :=
  upper_limit (right_limit d) (upper_ratio h l)

theorem squeeze (h : Fits (t+d) q d) (w : t.choose 2 < q) (l : 1 ≤ d) :
    Tendsto (ratio (t+d) q) atTop (𝓝 (1/(d:ℝ))) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' (left_limit t d) (right_limit d)
    ((eventually_gt_atTop 1).mono fun _ i => lower_ratio w l i) (upper_ratio h l)

theorem value (h : Fits (t+d) q d) (w : t.choose 2 < q) (l : 1 ≤ d) :
    c (t+d) q = 1/(d:ℝ) :=
  le_antisymm (upper h l) (lower w l)

#print axioms right_limit
#print axioms upper_ratio
#print axioms upper
#print axioms squeeze
#print axioms value
end Bounds667.Flags
