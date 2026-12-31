import ErdosGraph3.RamseyMeshConverge

/-!
# The dilation criterion for Erdős 77

It suffices to show convergence of the logarithmic exponent on the
dyadic orders and a one-sided comparison at all triples. The same
argument works for arbitrary integer thresholds with an inverse.
-/

noncomputable section
namespace RamseyGaps.Mesh
open Filter Real
open scoped Topology
open scoped Classical

variable {i j k l m n a b d J K : ℕ} {x y u v w z r ε : ℝ}

open Inverse

variable {B D : ℕ → ℕ}

def slope (D : ℕ → ℕ) (n : ℕ) := log (D n) / n

lemma ordered (h : Dual B D) (i : 0 < n) (l : n ≤ m) : D n ≤ D m := by
  by_contra! w
  have j := (h n (D m) i).mpr w
  exact (Nat.lt_irrefl _) ((h m _ (i.trans_le l)).mp (j.trans l))

lemma rising (h : Dual B D) : Rising (slope D) := by
  refine ⟨fun _ _ => div_nonneg (log_natCast_nonneg _) (by positivity),?_⟩
  intro n m i l
  have t := i.trans_le l
  rw [slope,slope,div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]
  by_cases e : D n = 0
  · rw [e,Nat.cast_zero,log_zero]
    exact log_natCast_nonneg _
  exact log_le_log (by positivity) (Nat.cast_le.mpr (ordered h i l))

lemma root_iff (h : Dual B D) :
    Tendsto (fun n : ℕ => (D n:ℝ) ^ (1/(n:ℝ))) atTop (𝓝 (exp r)) ↔
    Tendsto (slope D) atTop (𝓝 r) := by
  constructor
  · intro t
    have l := t.log (exp_pos _).ne'
    rw [log_exp] at l
    refine l.congr' ?_
    filter_upwards [h.right.eventually (eventually_gt_atTop 0)] with n i
    simp only [power_log i,log_exp,slope]
  intro t
  refine t.rexp.congr' ?_
  filter_upwards [h.right.eventually (eventually_gt_atTop 0)] with n i
  exact (power_log i n).symm

theorem ramsey (r : ℝ) :
    Tendsto (fun n : ℕ => (diag n:ℝ) ^ (1/(n:ℝ))) atTop (𝓝 (exp r)) ↔
    Dyadic (slope diag) r ∧ NoDrop (slope diag) :=
  (root_iff diagonal).trans (criterion (rising diagonal))
#print axioms ordered
#print axioms rising
#print axioms root_iff
#print axioms ramsey
end RamseyGaps.Mesh
