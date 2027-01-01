import ErdosGraph3.LocalGirthVolume

/-!
# Moore bounds for irregular graphs

The two parity cases of the Alon–Hoory–Linial bound, using
the equivalent local forest hypothesis and average degree on
an arbitrary finite set. The final inequalities keep only the
leading power.

References
* https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf
* https://arxiv.org/abs/1011.1058
-/

noncomputable section
namespace Bounds667.Growth
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u w : V} {n N m k p q r t a b d i j : ℕ}

theorem odd_girth (g : Sparse G S p) (f : Floor G S 2) (s : S.Nonempty) (l : 2*k ≤ p) :
    1 + avg G S * (∑ i ∈ range k, (avg G S - 1)^i) ≤ (#S:ℝ) := by
  cases k with
  | zero =>
    have a : 1 ≤ (#S:ℝ) := by exact_mod_cast (show 1 ≤ #S from card_pos.mpr s)
    simpa using a
  | succ k =>
    apply le_of_mul_le_mul_left _ (positive s)
    rw [mul_add,mul_one,← mul_assoc,mass_avg G s]
    exact le_trans (add_le_add le_rfl (volume_lower f s k)) (volume_odd g l)

theorem even_girth (g : Sparse G S p) (f : Floor G S 2) (s : S.Nonempty) (l : 2*k+1 ≤ p) :
    2 * (∑ i ∈ range (k+1), (avg G S - 1)^i) ≤ (#S:ℝ) := by
  apply le_of_mul_le_mul_left _ (mass_pos f s)
  rw [two_mul,mul_add]
  exact le_trans (add_le_add (volume_lower f s k) (volume_lower f s k)) (volume_even g l)

theorem power (g : Sparse G S p) (f : Floor G S 2) (s : S.Nonempty) (l : 2*k ≤ p) :
    (avg G S - 1)^k ≤ (#S:ℝ) := by
  have i := factor_pos f s
  have j := geom_sum_mul (avg G S - 1) k
  have a : 0 ≤ ∑ u ∈ range k, (avg G S - 1)^u := sum_nonneg fun _ _ => by positivity
  linarith only [odd_girth g f s l,j,a]

theorem twice_power (g : Sparse G S p) (f : Floor G S 2) (s : S.Nonempty) (l : 2*k+1 ≤ p) :
    2*(avg G S - 1)^k ≤ (#S:ℝ) := by
  have i := factor_pos f s
  refine le_trans ?_ (even_girth g f s l)
  rw [sum_range_succ]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (sum_nonneg fun _ _ => by positivity)) (by norm_num)
#print axioms odd_girth
#print axioms even_girth
#print axioms power
#print axioms twice_power
end Bounds667.Growth
