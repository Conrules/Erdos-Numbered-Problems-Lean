import ErdosGraph3.BookDegreeCeiling

/-!
# The rounding error and the logarithmic correction

One comparison factor tending to one will work simultaneously
for all values of t.
-/

noncomputable section
namespace Bounds159.Weight
open Finset SimpleGraph Real RamseyGaps RamseyGaps.Trace
open Bounds544.Shearer (deg backward deg_add residual total flip twice)
open scoped Classical

open Bounds87 (graphRamsey)
open Filter
open scoped Topology
variable {k t m : ℕ} {ε : ℝ}

open Bounds627.Scale (logs loglog vanish)

def factor (k : ℕ) := 1 - log (log k) / log k - log 4 / log k
def correction (k : ℕ) := (factor k)⁻¹ + log k / k

lemma factor_limit : Tendsto factor atTop (𝓝 1) := by
  have t := (loglog.const_sub 1).sub (logs.inv_tendsto_atTop.const_mul (log 4))
  unfold factor
  simpa only [Pi.inv_apply,mul_zero,sub_zero,div_eq_mul_inv] using t

theorem correction_limit : Tendsto (fun k => (correction k)^2) atTop (𝓝 1) := by
  have t := ((factor_limit.inv₀ one_ne_zero).add ((vanish 1).comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).pow 2
  simpa only [correction,pow_one,inv_one,add_zero,one_pow,Function.comp_def] using t

lemma scale_eq (l : 0 < log k) : scale k = factor k * log k := by
  rw [factor,scale,sub_mul,sub_mul,one_mul,div_mul_cancel₀ _ l.ne',div_mul_cancel₀ _ l.ne']

theorem scale_good : ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ 1 ≤ log k ∧ 0 < scale k := by
  filter_upwards [eventually_ge_atTop 1,logs.eventually_ge_atTop 1,
    factor_limit.eventually (lt_mem_nhds zero_lt_one)] with k a b c
  have d : 0 < log k := zero_lt_one.trans_le b
  rw [scale_eq d]
  exact ⟨a,b,mul_pos c d⟩
#print axioms factor_limit
#print axioms correction_limit
#print axioms scale_good
end Bounds159.Weight
