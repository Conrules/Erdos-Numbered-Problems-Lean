import ErdosGraph3.LocalGirthScale

/-!
# Removing rounding loss in the logarithmic bound

The degree shift absorbs the ceiling when the local test has
order at least four. The power and logarithmic factors then
separate.
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

def gain (p m k n : ℕ) := (log n - log m)/(k:ℝ) - log ((p:ℝ)+2)

lemma gain_le (u : 1 ≤ m) (i : 1 ≤ n) (k p : ℕ) :
    gain p m k n ≤ log (((cutoff m k n:ℝ)+3)/(p+2)) := by
  rw [gain,← radius_log u i,log_div (by positivity) (by positivity)]
  exact sub_le_sub (log_le_log (radius_pos u i k)
    ((radius_le m k n).trans (le_add_of_nonneg_right (by norm_num)))) le_rfl

lemma loss (u : 1 ≤ m) (i : 1 ≤ n) (a : 2 ≤ p) (k : ℕ) :
    (cutoff m k n:ℝ)+1-p ≤ radius m k n := by
  have b : (cutoff m k n:ℝ) < radius m k n + 1 :=
    Nat.ceil_lt_add_one (radius_pos u i k).le
  have w : 2 ≤ (p:ℝ) := by exact_mod_cast a
  linarith

theorem scale_bound (a : Allow (p+2) k m) (t : 2 ≤ p) (b : 1 ≤ k)
    (i : 1 ≤ n) (w : m*p^k ≤ n) :
    (n:ℝ) * gain p m k n ≤ radius m k n * (H (p+2) ((p+1).choose 2) n:ℝ) := by
  have v := scale_large a.pos b w
  exact (mul_le_mul_of_nonneg_left (gain_le a.pos i k p) (Nat.cast_nonneg n)).trans
    ((logarithmic a (by omega) b (by omega) (by omega) (scaled a.pos b n)).trans
      (mul_le_mul_of_nonneg_right (loss a.pos i t k) (Nat.cast_nonneg _)))
#print axioms gain_le
#print axioms loss
#print axioms scale_bound
end Bounds667.Growth
