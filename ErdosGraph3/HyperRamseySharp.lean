import ErdosGraph3.HyperRamseyRoot
import ErdosGraph3.HyperRamseyLopsided

/-!
# Improved finite bounds for Erdős 562 and 564

Use the lopsided saving either to increase the exponent by
1/(k-r), or to gain log 2 in the additive correction to the
coefficient. Both forms retain the midpoint shift.
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

open Real Filter
variable {r k m n t : ℕ} {x y a b u : ℝ}

lemma coefficient (_pr : 0 < r) (hk : r < k) (pa : 0 < a)
    (h : exp (((k-r:ℕ):ℝ)*(x*log 2)) <
      exp 1*a*((R r k-r).choose (k-r):ℝ)) :
    ((k:ℝ)+r-1)/2 + (2:ℝ)^x / exp 1 * factor (k-r) a < R r k := by
  have p := size_le r k
  have u := full_shift (by omega : 0 < k-r) (by omega : k-r ≤ R r k-r) pa h
  have e : exp (x*log 2 - 1) = (2:ℝ)^x/exp 1 := by
    rw [exp_sub,mul_comm,rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [e,Nat.cast_sub hk.le,Nat.cast_sub (show r ≤ R r k by omega)] at u
  linarith only [u]

theorem sharp (pr : 0 < r) (hk : r < k) :
    ((k:ℝ)+r-1)/2 + (2:ℝ)^((k.choose r:ℝ)/(k-r:ℕ)) / exp 1 *
      factor (k-r) (k.choose r) < R r k := by
  have c := choose_large pr hk
  have p : 0 < k-r := by omega
  apply coefficient pr hk (by exact_mod_cast (show 0 < k.choose r by omega))
  rw [←mul_assoc,mul_div_cancel₀ _ (by positivity),exp_nat_mul,exp_log (by norm_num)]
  exact cost c

theorem improved (pr : 0 < r) (hk : r < k)
    (q : ((k-r:ℕ):ℝ)*x = (k.choose r:ℝ)-1) :
    ((k:ℝ)+r-1)/2 + (2:ℝ)^x / exp 1 *
      (term (k-r) (k.choose r)+log 2) < R r k := by
  have c := choose_large pr hk
  have p : 0 < (k.choose r:ℝ) := by exact_mod_cast (show 0 < k.choose r by omega)
  have e : term (k-r) (k.choose r)+log 2 = term (k-r) ((k.choose r:ℝ)/2) := by
    unfold term
    rw [log_div p.ne' (by norm_num)]
    ring
  rw [e]
  refine lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (factor_least (by omega) _) (by positivity))) (coefficient pr hk (by positivity) ?_)
  rw [←mul_assoc,q,sub_mul,one_mul,exp_sub,exp_nat_mul,exp_log (by norm_num)]
  linarith only [cost c]

#print axioms sharp
#print axioms improved
end Bounds562
