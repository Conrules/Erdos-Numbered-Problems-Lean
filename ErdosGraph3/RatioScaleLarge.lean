import ErdosGraph3.RatioScaleSmall

/-!
# The reverse comparison at a larger order

Use N = ceil(n log⁴ n) to lower-bound the reciprocal product at n
in terms of the chromatic maximum at N.
-/

noncomputable section
namespace Bounds627.Scale
open Finset Real Filter Bounds627
open scoped Topology
open scoped Classical

variable {k m n i j : ℕ} {a b r s t w x y z ε : ℝ}

lemma large_order (i : 0 < n) (u : 2 ≤ log n) :
    n ≤ large n ∧ log (large n) ≤ right n * log n := by
  have p : 0 < log n := by linarith
  have t : (1:ℝ) ≤ n := by exact_mod_cast i
  have l : (n:ℝ) ≤ n*(log n)^4 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
  have j : n ≤ large n := by
    exact Nat.cast_le (α := ℝ) |>.mp (l.trans (Nat.le_ceil _))
  have g := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ n*(log n)^4)
  have v : (large n:ℝ) ≤ 2*(n*(log n)^4) := by unfold large;linarith
  have w := log_le_log (Nat.cast_pos.mpr (i.trans_le j)) v
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,Nat.cast_ofNat] at w
  refine ⟨j,?_⟩
  rw [right,add_mul,div_mul_cancel₀ _ p.ne',one_mul]
  linarith only [w,log_le_log (by norm_num) u]

theorem large_bound (i : 0 < n) (u : 2 ≤ log n) :
    chrom (large n) ≤ (right n)^2 * (prod n + error n) := by
  obtain ⟨j,k⟩ := large_order i u
  have w : 0 < log n := by linarith
  rw [add_comm (prod n),mul_add]
  apply estimate (i.trans_le j) i k
  have t := pow_le_pow_left₀ (log_natCast_nonneg _) k 2
  refine (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg n)).trans ?_
  have v : (n:ℝ)*(log n)^4 ≤ large n := Nat.le_ceil _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left v
    (by unfold error;positivity : 0 ≤ (right n)^2 * error n))
  unfold error
  field_simp
  exact le_rfl
#print axioms large_order
#print axioms large_bound
end Bounds627.Scale
