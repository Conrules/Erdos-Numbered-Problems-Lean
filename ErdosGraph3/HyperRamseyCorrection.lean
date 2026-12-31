import ErdosGraph3.HyperRamseyFactorials

/-!
# Second-order terms for each fixed uniformity

On the log scale the main term is log k - 1 plus the exact
exponent times log 2. Linearise the exponential while accounting
for all r missing powers.
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

open Real Filter
variable {r k m n t : ℕ} {x y a b u : ℝ}

lemma discount {d t : ℝ} (h : 0 < d) (p : 2*d ≤ x) (q : x < t) :
    (t-d) * log (t-x) ≤ (t-d) * log t - x := by
  have a : 0 < x := by linarith
  have b : 0 < t := by linarith
  have v : 0 < 2*t-x := by linarith
  have l : x/(2*t-x) < 1 := (div_lt_one v).mpr (by linarith)
  have i := sum_range_le_log_div (div_nonneg a.le v.le) l 1
  have e : (1+x/(2*t-x))/(1-x/(2*t-x)) = t/(t-x) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]
    field_simp
    ring
  rw [e,log_div b.ne' (sub_pos.mpr q).ne'] at i
  norm_num at i
  have h : x ≤ (2*(t-d))*(x/(2*t-x)) := by
    rw [←mul_div_assoc,le_div_iff₀ v]
    nlinarith
  linarith only [h,mul_le_mul_of_nonneg_left i (show 0 ≤ t-d by linarith)]

lemma main_log (pr : 0 < r) (hk : r < k)
    (q : ((k-r:ℕ):ℝ)*x = (k.choose r:ℝ)-1) :
    ((k-r:ℕ):ℝ)*(log k-1+x*log 2)-correction r k <
      ((k-r:ℕ):ℝ)*log ((R r k:ℝ)-((k:ℝ)+r-1)/2) := by
  have j := size_le r k
  have h := log_centered (Nat.sub_le_sub_right j r) (Nat.choose_pos hk.le)
    (cost (choose_large pr hk))
  have e : ((R r k-r:ℕ):ℝ)-(((k-r:ℕ):ℝ)-1)/2 = (R r k:ℝ)-((k:ℝ)+r-1)/2 := by
    rw [Nat.cast_sub hk.le,Nat.cast_sub (hk.le.trans j)]
    ring
  rw [e] at h
  rw [mul_add,←mul_assoc _ x,q]
  linarith only [factorial_ratio (pr.trans hk) hk.le,h]

theorem explicit (pr : 0 < r) (hk : r < k)
    (q : ((k-r:ℕ):ℝ)*x = (k.choose r:ℝ)-1)
    (l : 2*(r:ℝ) ≤ y) (h : correction r k ≤ y) :
    ((k:ℝ)+r-1)/2 + (2:ℝ)^x / exp 1 * (k-y) < R r k := by
  have a : (k:ℝ) ≤ R r k := by exact_mod_cast size_le r k
  have p : (r:ℝ) < k := by exact_mod_cast hk
  have z : (0:ℝ) < r := by exact_mod_cast pr
  have u : 0 < (R r k:ℝ)-((k:ℝ)+r-1)/2 := by linarith
  rw [add_comm,←lt_sub_iff_add_lt]
  rcases lt_or_ge y (k:ℝ) with i|i
  · have w := main_log pr hk q
    rw [Nat.cast_sub hk.le] at w
    apply (log_lt_log_iff (mul_pos (by positivity) (sub_pos.mpr i)) u).mp
    rw [log_mul (by positivity) (sub_pos.mpr i).ne',log_div (by positivity)
      (by positivity),log_rpow (by norm_num),log_exp]
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr p).le
    linarith only [w,discount z l i,h]
  exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr i)) u

#print axioms main_log
#print axioms explicit
end Bounds562
