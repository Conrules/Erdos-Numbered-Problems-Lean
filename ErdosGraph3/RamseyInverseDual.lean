import ErdosGraph3.SkewInverseThreshold
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Generalized inverses of integer thresholds

The inverse need not be strict or have bounded jumps. The two
adjacent evaluations bracket the quantity to be estimated.
-/

noncomputable section
namespace RamseyGaps.Inverse
open Filter Real
open scoped Topology
open scoped Classical

variable {B D : ℕ → ℕ} {m n k : ℕ} {r c : ℝ}

def Dual (B D : ℕ → ℕ) : Prop := ∀ m n, 0 < m → (B n ≤ m ↔ n < D m)

lemma Dual.left (h : Dual B D) : Tendsto B atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (D (k+1))] with n i
  by_contra! w
  exact i.not_gt ((h (k+1) n (by omega)).mp (by omega))

lemma Dual.right (h : Dual B D) : Tendsto D atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [eventually_ge_atTop (B k),eventually_gt_atTop 0] with m i j
  exact ((h m k j).mp i).le

lemma Dual.bracket_left (h : Dual B D) :
    ∀ᶠ n in atTop, 0 < D (B n-1) ∧ D (B n-1) ≤ n ∧ n < D (B n) := by
  filter_upwards [h.left.eventually_ge_atTop 2,
    (h.right.comp ((tendsto_sub_atTop_nat 1).comp h.left)).eventually
      (eventually_gt_atTop 0)] with n i j
  refine ⟨j,le_of_not_gt ?_,(h (B n) n (by omega)).mp le_rfl⟩
  intro l
  have w := (h (B n-1) n (by omega)).mpr l
  omega

lemma Dual.bracket_right (h : Dual B D) :
    ∀ᶠ m in atTop, 2 ≤ D m ∧ 0 < B (D m-1) ∧ B (D m-1) ≤ m ∧ m < B (D m) := by
  filter_upwards [eventually_gt_atTop 0,h.right.eventually_ge_atTop 2,
    (h.left.comp ((tendsto_sub_atTop_nat 1).comp h.right)).eventually
      (eventually_gt_atTop 0)] with m i j l
  exact ⟨j,l,(h m _ i).mpr (by omega),lt_of_not_ge fun w =>
    (Nat.lt_irrefl _) ((h m (D m) i).mp w)⟩
#print axioms Dual.left
#print axioms Dual.right
#print axioms Dual.bracket_left
#print axioms Dual.bracket_right
end RamseyGaps.Inverse
