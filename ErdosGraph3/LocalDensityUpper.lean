import ErdosGraph3.LocalDensityLimits

/-!
# A general upper bound for the exponent in Erdős 667

For r = choose(p,2) − q ≥ 1 the upper bound is (p−2)/r.
This is the local lemma estimate of the working report at
https://erdosproblemaday.com/report/667, Section 3. Here it
follows from the finite counting criterion for every n.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

open Bounds627.Scale (logs loglog)
open scoped Topology
variable {n p q r m k : ℕ} {u v A₀ ε : ℝ} {f : ℕ → ℝ}

lemma negligible (u A₀ : ℝ) :
    Tendsto (fun n : ℕ => u + A₀ / log n + log (log n) / log n) atTop (𝓝 u) := by
  simpa only [Pi.inv_apply,div_eq_mul_inv,mul_zero,add_zero] using
    (((logs.inv_tendsto_atTop.const_mul A₀).const_add u).add loglog)

lemma log_estimate (h : 3 ≤ p) (v : 1 ≤ r) (e : r+q = p.choose 2)
    (l : 1 ≤ n) (a : 1 ≤ log n) :
    ratio p q n ≤ slope p r + (log (cost p r)+log (A p r))/log n + log (log n)/log n := by
  have b : 0 < log n := zero_lt_one.trans_le a
  have i := cost_pos p r
  have j : 0 < scale p r n := by linarith only [scale_large p r l]
  have g : (0:ℝ) < H p q n := by exact_mod_cast H_pos l
  have w := log_le_log g ((effective h v e l).le.trans (cost_bound p r l a))
  rw [log_mul (by positivity) b.ne',log_mul i.ne' j.ne',log_scale p r l] at w
  rw [ratio,div_le_iff₀ b,add_mul,add_mul,div_mul_cancel₀ _ b.ne',div_mul_cancel₀ _ b.ne']
  linarith only [w]

theorem upper (h : 3 ≤ p) (v : 1 ≤ r) (e : r+q = p.choose 2) :
    c p q ≤ ((p:ℝ)-2)/r := by
  have w : slope p r = ((p:ℝ)-2)/r := by
    rw [slope,Nat.cast_sub (show 2 ≤ p by omega),Nat.cast_ofNat]
  rw [← w]
  refine upper_limit (negligible _ (log (cost p r)+log (A p r))) ?_
  filter_upwards [eventually_ge_atTop 1,logs.eventually_ge_atTop 1] with n l a
  exact log_estimate h v e l a
#print axioms log_estimate
#print axioms upper
end Bounds667
