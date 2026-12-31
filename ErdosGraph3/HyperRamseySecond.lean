import ErdosGraph3.HyperRamseyTen
import Mathlib.Data.Nat.Choose.Cast

/-!
# Explicit second terms for Erdős 1029 and 564

For graphs the lopsided argument earns an additional log 2
in the coefficient compared to the unsplit criterion. For triples
the loss in that coefficient is (5/2) log k plus a constant.
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

open Real Filter
variable {r k m n t : ℕ} {x y a b u : ℝ}

theorem graph_second (h : 10 ≤ k) :
    ((k:ℝ)+1)/2 + √2 / exp 1 * 2^((k:ℝ)/2) *
      (k - 3/2*log k - 3 + log 4 + log (2*π)/2) < RamseyGaps.diag k := by
  have e : ((k-2:ℕ):ℝ)*(((k:ℝ)+1)/2) = (k.choose 2:ℝ)-1 := by
    rw [Nat.cast_sub (by omega),Nat.cast_ofNat,Nat.cast_choose_two]
    ring
  have v := explicit (by decide : 0 < 2) (by omega) e
    (by simpa using (floor_2 (show (10:ℝ) ≤ k by exact_mod_cast h)) :
      2*(↑(2:ℕ):ℝ) ≤ correction 2 k) le_rfl
  have a : log (4:ℝ) = log 2 + log 2 := by rw [←log_mul (by norm_num) (by norm_num)];norm_num
  rw [graph_eq _ (by omega),show ((k:ℝ)+1)/2 = k/2+1/2 by ring,
    rpow_add (by norm_num : (0:ℝ) < 2),←sqrt_eq_rpow] at v
  norm_num [correction,Nat.factorial] at v
  rw [a]
  convert v using 1
  ring

theorem triple_second (h : 10 ≤ k) :
    ((k:ℝ)+2)/2 + (2:ℝ)^(((k:ℝ)^2+2)/6) / exp 1 *
      (k - 5/2*log k - 4 + log 12 + log (2*π)/2) < R 3 k := by
  have e : ((k-3:ℕ):ℝ)*(((k:ℝ)^2+2)/6) = (k.choose 3:ℝ)-1 := by
    rw [triple_count (by omega),Nat.cast_sub (by omega),Nat.cast_ofNat]
    ring
  have v := explicit (by decide : 0 < 3) (by omega) e
    (by simpa using (floor_3 (show (10:ℝ) ≤ k by exact_mod_cast h)) :
      2*(↑(3:ℕ):ℝ) ≤ correction 3 k) le_rfl
  have a : log (12:ℝ) = log 2 + log 6 := by rw [←log_mul (by norm_num) (by norm_num)];norm_num
  norm_num [correction,Nat.factorial] at v
  rw [a]
  linarith only [v]

#print axioms graph_second
#print axioms triple_second
end Bounds562
