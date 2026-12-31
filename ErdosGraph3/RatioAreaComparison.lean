import ErdosGraph3.RatioAreaTriples
import ErdosGraph3.RamseyDropsDensity

/-!
# Comparing the product exponent with the diagonal exponent

The subexponential comparison is equivalent to planar density zero
of the pairs giving a fixed positive gain. No convergence is assumed.
-/

noncomputable section
namespace Bounds627.Area
open Finset Real Filter RamseyGaps Bounds627 Bounds627.Pascal
open scoped Topology
open scoped Classical

variable {k m n i j a b d s t : ℕ} {r x y u v w ε : ℝ} {H : ℕ → ℝ}

def diagonal (k : ℕ) := log (RamseyGaps.diag k)

def excess (k : ℕ) := Mesh.slope P k - Mesh.slope RamseyGaps.diag k

lemma regular_diagonal : Regular diagonal :=
  fun _ _ i h => Drops.increment i h

lemma diag_order (i : 0 < k) : RamseyGaps.diag k ≤ P k :=
  (Mesh.ordered Inverse.diagonal i (Nat.le_succ k)).trans (diag_le k)

lemma excess_nn (i : 0 < k) : 0 ≤ excess k := by
  apply sub_nonneg.mpr
  exact div_le_div_of_nonneg_right
    (log_le_log (Drops.pos i) (Nat.cast_le.mpr (diag_order i))) (by positivity)

lemma excess_le (i : 0 < k) :
    excess k ≤ ε ↔ log (P k) ≤ diagonal k + ε*k := by
  unfold excess Mesh.slope diagonal
  rw [←sub_div,div_le_iff₀ (by positivity),sub_le_iff_le_add']

theorem comparison : Rare diagonal ↔ Tendsto excess atTop (𝓝 0) := by
  rw [criterion regular_diagonal,Metric.tendsto_nhds]
  constructor
  · intro h ε p
    filter_upwards [h _ (half_pos p),eventually_gt_atTop 0] with k j i
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (excess_nn i)]
    exact ((excess_le i).mpr j).trans_lt (half_lt_self p)
  intro h ε p
  filter_upwards [h ε p,eventually_gt_atTop 0] with k j i
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (excess_nn i)] at j
  exact (excess_le i).mp j.le
#print axioms diag_order
#print axioms excess_nn
#print axioms comparison
end Bounds627.Area
