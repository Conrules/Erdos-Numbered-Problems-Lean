import ErdosGraph3.LocalDensityExtremal

/-!
# Exponent consequences of polynomial bounds

Taking logarithms turns the degree and book estimates into
lower bounds for c. The linear case also gives equality.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

open Bounds627.Scale (logs loglog)
open scoped Topology
variable {n p q r m k : ℕ} {u v A₀ ε : ℝ} {f : ℕ → ℝ}

lemma polynomial (a : 0 < A₀) (t : 1 ≤ k)
    (h : ∀ n : ℕ, 1 ≤ n → (n:ℝ) ≤ A₀ * (H p q n:ℝ)^k) :
    1/(k:ℝ) ≤ c p q := by
  have d : 0 < (k:ℝ) := by exact_mod_cast t
  have u : Tendsto (fun n : ℕ => 1/(k:ℝ) - (log A₀ / k)/log n) atTop (𝓝 (1/(k:ℝ))) := by
    simpa only [Pi.inv_apply,div_eq_mul_inv,mul_zero,sub_zero] using
      ((logs.inv_tendsto_atTop.const_mul (log A₀ / k)).const_sub (1/(k:ℝ)))
  refine lower_limit u ?_
  filter_upwards [eventually_gt_atTop 1] with n i
  have b : 1 < (n:ℝ) := by exact_mod_cast i
  have l := log_pos b
  have j : (0:ℝ) < H p q n := by exact_mod_cast H_pos i.le
  have w := log_le_log (zero_lt_one.trans b) (h n i.le)
  rw [log_mul a.ne' (by positivity),log_pow] at w
  rw [ratio,le_div_iff₀ l,sub_mul,div_mul_cancel₀ _ l.ne',one_div,inv_mul_eq_div,
    ← sub_div,div_le_iff₀ d]
  linarith only [w]

theorem linear (v : r < p) (e : r+q = (p+1).choose 2) :
    c (p+1) q = 1 := by
  apply le_antisymm (c_le_one _ _)
  have t : (0:ℝ) < p := Nat.cast_pos.mpr (by omega)
  suffices 1/(↑(1:ℕ):ℝ) ≤ c (p+1) q by simpa
  refine polynomial t le_rfl fun n _ => ?_
  rw [pow_one,mul_comm]
  exact_mod_cast degree_lower v e n

theorem square_root (v : r ≤ 2*p) (e : r+q = (p+2).choose 2) :
    1/2 ≤ c (p+2) q := by
  suffices 1/(↑(2:ℕ):ℝ) ≤ c (p+2) q by simpa
  refine polynomial (show 0 < (p:ℝ)+1 by positivity) (by decide) fun n l => ?_
  have a := H_pos (p := p+2) (q := q) l
  have b : n ≤ (p+1)*(H (p+2) q n)^2 := by
    refine (book_lower v e n).trans ?_
    have w := Nat.mul_le_mul_left (H (p+2) q n) a
    linarith
  exact_mod_cast b
#print axioms polynomial
#print axioms linear
#print axioms square_root
end Bounds667
