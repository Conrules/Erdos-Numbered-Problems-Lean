import ErdosGraph3.ChromaLocalMiddle

/-!
# Converting mean degree to a lower bound with a linear factor

For a core on n vertices, an extra 6 log n of average
degree pays for the factor n and the first-moment loss.
-/

noncomputable section
namespace Bounds87.Dense
open Finset SimpleGraph Real RamseyGaps Filter
open scoped Classical

open RamseyGaps.Spencer

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
  {S T B U : Finset V} {x y : V} {n k m N j t d b : ℕ} {a c p q z ε : ℝ}

lemma leading_lt : √2 / exp 1 < 1 := by
  rw [div_lt_one (exp_pos 1)]
  have r : √2 < 2 := (sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  exact r.trans_le (by linarith only [add_one_le_exp 1])

lemma payment (p : 6 ≤ n) :
    log n + log 2 / n < (6 * log n)/2 * log 2 := by
  have s := log_one p
  have v : (6:ℝ) ≤ n := by exact_mod_cast p
  have u : log 2 / n ≤ 1 := (div_le_iff₀ (by linarith : (0:ℝ) < n)).mpr
    (by linarith only [v,log_two_lt_d9])
  have m := mul_lt_mul_of_pos_right log_two_gt_d9 (show 0 < log n by linarith)
  linarith only [m,s,u]

variable [Fintype V]

theorem surplus (p : 6 ≤ #S) (g : c < √2 / exp 1)
    (v : (z + 6*log #S)/2 * log 2 - log 2 / #S ≤ log (diagonalGraphRamsey G)) :
    c*#S*2^(z/2) < diagonalGraphRamsey G := by
  have t : 0 < #S := by omega
  have x : (0:ℝ) < #S := by exact_mod_cast t
  have y := Nat.cast_pos (α := ℝ) |>.mpr (t.trans_le ((card_le_univ S).trans (order G)))
  have r : c * #S ≤ (#S:ℝ) := mul_le_of_le_one_left x.le (g.trans leading_lt).le
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right r (by positivity)) ?_
  apply (log_lt_log_iff (by positivity) y).mp
  rw [log_mul x.ne' (by positivity),log_rpow (by norm_num)]
  linarith only [payment p,v]

#print axioms leading_lt
#print axioms payment
#print axioms surplus
end Bounds87.Dense
