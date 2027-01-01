import ErdosGraph3.BookDegreeLimit

/-!
# Controlling the square of the chosen index

The loss from taking the ceiling is included in the comparison.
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

lemma index_bound (u : 1 ≤ k) (l : 1 ≤ log k) (p : 0 < scale k) :
    (index k:ℝ) ≤ correction k * (k/log k) := by
  have a : (0:ℝ) < k := by exact_mod_cast u
  have b := zero_lt_one.trans_le l
  have w := (Nat.ceil_lt_add_one (div_nonneg a.le p.le)).le
  refine w.trans (le_of_eq ?_)
  rw [scale_eq b,correction,add_mul,div_mul_div_cancel₀ a.ne',div_self b.ne']
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem small (h : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 1 ≤ k ∧ 2 ≤ index k ∧
      (k:ℝ) ≤ index k * log (((index k:ℝ)+2)/4) ∧
      (index k:ℝ)^2 ≤ (1+ε) * ((k:ℝ)/log k)^2 := by
  filter_upwards [scale_good,
      correction_limit.eventually (gt_mem_nhds (lt_add_of_pos_right _ h))] with k a b
  obtain ⟨i,j,l⟩ := a
  refine ⟨i,index_ok j l,log_bounds j l,?_⟩
  have w := pow_le_pow_left₀ (Nat.cast_nonneg _) (index_bound i j l) 2
  rw [mul_pow] at w
  exact w.trans (mul_le_mul_of_nonneg_right b.le (sq_nonneg _))

lemma drop_lower (p : 1 ≤ t) (q : 2 ≤ m) : t*m^2 - m + 1 ≤ t*m^2 := by
  have e := size_identity p (show 1 ≤ m by omega)
  change size t m ≤ t*m^2
  omega
#print axioms index_bound
#print axioms small
#print axioms drop_lower
end Bounds159.Weight
