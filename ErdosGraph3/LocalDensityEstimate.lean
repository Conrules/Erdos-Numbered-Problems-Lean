import ErdosGraph3.LocalDensityScale

/-!
# An explicit upper estimate for all n

Given p ≥ 3 and r ≥ 1, the bound uses exponent (p−2)/r and
one extra logarithm. There is no subsequence restriction.
-/

noncomputable section
namespace Bounds667
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Filter
open scoped Classical

variable {V : Type} {G J : SimpleGraph V} {S B T E P Q : Finset V}
  {x y z w : V} {n N m k p q r t a b d i j : ℕ}

lemma short_bound (p : ℕ) (v : 1 ≤ r) (l : 1 ≤ n) :
    4*((n-2).choose (p-2):ℝ)*((p.choose 2).choose (r+1):ℝ) ≤
      (2*scale p r n+1/2)^r := by
  have a := A_large p r
  have u : 4*((p.choose 2).choose (r+1):ℝ) ≤ A p r := by
    unfold A
    linarith
  have b : A p r ≤ (A p r)^r := by
    simpa only [pow_one] using pow_le_pow_right₀ (show 1 ≤ A p r by linarith) v
  have c := scale_large p r l
  refine le_trans ?_ (pow_le_pow_left₀ (show 0 ≤ scale p r n by linarith only [c])
    (show scale p r n ≤ 2*scale p r n+1/2 by linarith only [c]) r)
  rw [scale_power p n v,mul_right_comm]
  exact mul_le_mul (u.trans b) (Orders.crude n (p-2)) (by positivity)
    (pow_nonneg (by linarith only [a]) _)

def estimate (p r n : ℕ) :=
  (↑(2*r+3:ℕ)+1:ℝ)*(4*scale p r n+1)*log (scale p r n) + 2

theorem effective (h : 3 ≤ p) (v : 1 ≤ r) (e : r+q = p.choose 2) (l : 1 ≤ n) :
    (H p q n:ℝ) < estimate p r n := by
  have a := scale_large p r l
  have b : 0 < scale p r n := by linarith
  have g : 0 ≤ log (scale p r n) := log_nonneg (by linarith)
  by_contra! z
  unfold estimate at z
  have t : 2 ≤ H p q n := by
    have j : (2:ℝ) ≤ H p q n := (le_add_of_nonneg_left (by positivity)).trans z
    exact_mod_cast j
  have w := Orders.blue (show 3 ≤ 2*r+3 by omega) t a (scale_order h v l)
    (le_sub_iff_add_le.mpr z)
  exact Nat.lt_irrefl _ (criterion e t (by positivity) (short_bound p v l) w)
#print axioms short_bound
#print axioms effective
end Bounds667
