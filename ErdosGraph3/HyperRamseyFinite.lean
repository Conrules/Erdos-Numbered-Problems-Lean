import ErdosGraph3.HyperRamseyLog

/-!
# A shifted Spencer bound in all uniformities

The exponent x is (choose(k,r)-1)/(k-r). The multiplicative
correction uses both the factorial and the number of variables
in a forbidden block.
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

open Real Filter
variable {r k m n t : ℕ} {x y a b u : ℝ}

lemma choose_large (pr : 0 < r) (hk : r < k) : 2 ≤ k.choose r := by
  have q := Nat.choose_le_choose r hk
  rw [Nat.choose_succ_self_right] at q
  omega

theorem finite (pr : 0 < r) (hk : r < k)
    (q : (((k-r:ℕ):ℝ))*x = (k.choose r:ℝ)-1) :
    ((k:ℝ)+r-1)/2 + (2:ℝ)^x / exp 1 * term (k-r) (k.choose r) < R r k := by
  have c := choose_large pr hk
  have w := forced_incidence c
  have v : exp (((k-r:ℕ):ℝ)*(x*log 2)) = (2:ℝ)^(k.choose r-1) := by
    rw [←mul_assoc,q,←Nat.cast_one (R := ℝ),←Nat.cast_sub (by omega : 1 ≤ k.choose r),
      exp_nat_mul,exp_log (by norm_num)]
  rw [←v] at w
  have p := size_le r k
  have u := shifted (by omega : 0 < k-r) (by omega : k-r ≤ R r k-r)
    (by exact_mod_cast (show 0 < k.choose r by omega) : (0:ℝ) < k.choose r) w
  have e : exp (x*log 2 - 1) = (2:ℝ)^x/exp 1 := by
    rw [exp_sub,mul_comm,rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [e,Nat.cast_sub hk.le,Nat.cast_sub (show r ≤ R r k by omega)] at u
  linarith only [u]

theorem uniform (pr : 0 < r) (hk : r < k) :
    ((k:ℝ)+r-1)/2 + (2:ℝ)^(((k.choose r:ℝ)-1)/(k-r:ℕ)) /
      exp 1 * term (k-r) (k.choose r) < R r k := by
  apply finite pr hk
  have g : 0 < k-r := by omega
  field_simp

#print axioms finite
#print axioms uniform
end Bounds562
