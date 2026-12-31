import ErdosGraph3.RatioScaleBasic

/-!
# An upper comparison at a slightly smaller order

At m = ceil(n/log⁴ n) the elementary cutoff costs a term of
order 1/log² n. The change of the logarithmic factor tends to one.
-/

noncomputable section
namespace Bounds627.Scale
open Finset Real Filter Bounds627
open scoped Topology
open scoped Classical

variable {k m n i j : ℕ} {a b r s t w x y z ε : ℝ}

def small (n : ℕ) := ⌈(n:ℝ) / (log n)^4⌉₊

def large (n : ℕ) := ⌈(n:ℝ) * (log n)^4⌉₊

def left (n : ℕ) := 1 - 4*log (log n) / log n

def right (n : ℕ) := 1 + 5*log (log n) / log n

def error (n : ℕ) := 1/(log n)^2

lemma small_log (i : 0 < n) (u : 0 < log n) :
    left n * log n ≤ log (small n) := by
  have h := log_le_log (by positivity : (0:ℝ) < n/(log n)^4)
    (Nat.le_ceil ((n:ℝ)/(log n)^4))
  rw [log_div (by positivity) (by positivity),log_pow,Nat.cast_ofNat] at h
  rw [left,sub_mul,div_mul_cancel₀ _ u.ne',one_mul]
  exact h

lemma small_order (i : 0 < n) (u : 0 < log n) (w : (log n)^4 ≤ n) :
    0 < small n ∧ (small n:ℝ) * (log n)^2 ≤ 2*error n * n := by
  have t : 1 ≤ (n:ℝ)/(log n)^4 := (one_le_div (by positivity)).mpr w
  have l := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ n/(log n)^4)
  have g : (small n:ℝ) ≤ 2*((n:ℝ)/(log n)^4) := by unfold small;linarith
  have j : 0 < small n := Nat.ceil_pos.mpr (by positivity)
  refine ⟨j,(mul_le_mul_of_nonneg_right g (sq_nonneg _)).trans_eq ?_⟩
  unfold error
  field_simp

theorem small_bound (i : 0 < n) (u : 0 < log n) (w : (log n)^4 ≤ n)
    (h : 0 < left n) :
    chrom n ≤ 2*error n + (left n)⁻¹ ^ 2 * prod (small n) := by
  obtain ⟨j,g⟩ := small_order i u w
  exact estimate i j ((le_inv_mul_iff₀ h).mpr (small_log i u)) g
#print axioms small_log
#print axioms small_order
#print axioms small_bound
end Bounds627.Scale
