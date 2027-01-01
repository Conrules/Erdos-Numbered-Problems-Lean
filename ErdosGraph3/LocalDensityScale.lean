import ErdosGraph3.LocalDensityFinite

/-!
# The scale selected by the short constraints

Use a constant multiple of n to the power (p−2)/r.
The constant absorbs the choices of r+1 edges.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

def A (p r : ℕ) : ℝ := 4 * ((p.choose 2).choose (r+1) + 1 : ℝ)
def slope (p r : ℕ) := (↑(p-2:ℕ) : ℝ) / r
def scale (p r n : ℕ) := A p r * (n:ℝ) ^ slope p r

lemma A_large (p r : ℕ) : 4 ≤ A p r := by
  unfold A
  linarith only [Nat.cast_nonneg (α := ℝ) ((p.choose 2).choose (r+1))]

lemma slope_nonneg (p r : ℕ) : 0 ≤ slope p r := by unfold slope;positivity

lemma scale_large (p r : ℕ) (l : 1 ≤ n) : 2 ≤ scale p r n := by
  have a : 2 ≤ A p r := le_trans (by norm_num) (A_large _ _)
  have b := one_le_rpow (show 1 ≤ (n:ℝ) by exact_mod_cast l) (slope_nonneg p r)
  simpa only [scale,mul_one] using mul_le_mul a b zero_le_one (by linarith)

lemma scale_power (p n : ℕ) (v : 1 ≤ r) :
    (scale p r n)^r = (A p r)^r * (n:ℝ)^(p-2) := by
  have a : (0:ℝ) < r := by exact_mod_cast v
  rw [scale,mul_pow,← rpow_mul_natCast (Nat.cast_nonneg _),slope,
    div_mul_cancel₀ _ a.ne',rpow_natCast]

lemma scale_order (h : 3 ≤ p) (v : 1 ≤ r) (l : 1 ≤ n) :
    (n:ℝ)^2 ≤ (scale p r n)^(2*r+3+1) := by
  have a : (n:ℝ) ≤ (scale p r n)^r := by
    rw [scale_power _ _ v]
    have t := pow_le_pow_right₀ (show (1:ℝ) ≤ n by exact_mod_cast l)
      (show 1 ≤ p-2 by omega)
    rw [pow_one] at t
    exact t.trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (show 1 ≤ A p r by linarith only [A_large p r])))
  refine (pow_le_pow_left₀ (Nat.cast_nonneg _) a 2).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith only [scale_large p r l]) (by omega)
#print axioms scale_large
#print axioms scale_power
#print axioms scale_order
end Bounds667
