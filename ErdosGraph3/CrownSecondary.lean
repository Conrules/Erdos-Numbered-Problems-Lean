import ErdosGraph3.CrownTwelve

/-!
# Erdős 766. A positive second term at twelve edges

The two-term construction for the full cube survives the
minimum over all twelve-edge patterns on eight vertices.
For the other alternative, any coefficient strictly between
the cube lower coefficient and 3/4 absorbs the secondary term.
-/

noncomputable section
namespace Bounds766.Crown
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

open Filter Real Bounds576
variable {c : ℝ}

lemma seven_large (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, lead*n*√(n:ℝ) + c*n*√(√(n:ℝ)) <
      (minExtremalNumber n 7 10).toNat := by
  obtain ⟨a,h,b⟩ := exists_between lead_small
  have t : Tendsto (fun n : ℕ => √(√(n:ℝ))) atTop atTop :=
    tendsto_sqrt_atTop.comp Leading.sqrt_large
  have q := (t.const_mul_atTop (sub_pos.mpr h)).eventually (eventually_gt_atTop c)
  filter_upwards [q,Layers.erdos_766_ten_lower b,eventually_gt_atTop (0:ℕ)] with n v g p
  change c < (a-lead)*√(√(n:ℝ)) at v
  have l := mul_lt_mul_of_pos_right v (show 0 < √(√(n:ℝ)) by positivity)
  rw [mul_assoc (a-lead),← sq,sq_sqrt (sqrt_nonneg _)] at l
  linarith only [g,mul_lt_mul_of_pos_right l (show 0 < (n:ℝ) by positivity)]

theorem erdos_766_twelve_second (h : c < nextTerm) :
    ∃ᶠ n : ℕ in atTop, lead*n*√(n:ℝ) + c*n*√(√(n:ℝ)) <
      ((minExtremalNumber n 8 12).toNat:ℝ) := by
  refine ((erdos_576_correction h).and_eventually
    ((seven_large c).and (eventually_ge_atTop (sufficientOrder 8)))).mono ?_
  rintro n ⟨b,a,u⟩
  exact (lt_min a b).trans_le (min_bound u (min_le_left ..) (min_le_right ..))

theorem numerical_second :
    ∃ᶠ n : ℕ in atTop,
      √((40*√10-112)/27)*n*√(n:ℝ) + 38/1000*n*√(√(n:ℝ)) <
        ((minExtremalNumber n 8 12).toNat:ℝ) := by
  rw [← lead_eval]
  exact erdos_766_twelve_second next_lower

#print axioms seven_large
#print axioms erdos_766_twelve_second
#print axioms numerical_second
end Bounds766.Crown
