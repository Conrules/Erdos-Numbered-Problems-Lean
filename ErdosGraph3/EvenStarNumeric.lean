import ErdosGraph3.EvenStarLower

/-!
# Explicit rational coefficients for all large palettes

The decimal lower bounds 0.857448 and 0.893308 are
certified by comparisons of integer powers of rationals.
Both coefficients are rounded down.
-/

noncomputable section
namespace Bounds555.Star
open Finset SimpleGraph Bounds572
open Function (Injective Embedding)
open scoped Classical

variable {V W C : Type} {d k m n q : ℕ}

open Filter Real
open scoped Topology

variable {a b c : ℝ}

theorem numeric (z : 2 ≤ d) (t : 1 ≤ a) (e : a^5 < (d:ℝ)^4)
    (l : (c/2)^4 < ((a-1)/(d:ℝ))^5) : c < bound d := by
  have h : a < (d:ℝ)^(power 4) := by
    apply (pow_lt_pow_iff_left₀ (by linarith) (by positivity) (by decide : (5:ℕ) ≠ 0)).mp
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ (d:ℝ)),
      show power 4*↑(5:ℕ) = ↑(4:ℕ) by norm_num [power],Real.rpow_natCast]
    exact e
  have b : (a-1)/(d:ℝ) ≤ gain d := by
    exact div_le_div_of_nonneg_right (sub_le_sub_right h.le _) (by positivity)
  have g := l.trans_le (pow_le_pow_left₀
    (div_nonneg (sub_nonneg.mpr t) (by positivity)) b 5)
  by_cases w : 0 ≤ c
  · have i : c/2 < (gain d)^((power 4)⁻¹) := by
      apply (pow_lt_pow_iff_left₀ (by positivity)
        (Real.rpow_nonneg (gain_pos z).le _) (by decide : (4:ℕ) ≠ 0)).mp
      rw [← Real.rpow_mul_natCast (gain_pos z).le,
        show (power 4)⁻¹*↑(4:ℕ) = ↑(5:ℕ) by norm_num [power],Real.rpow_natCast]
      exact g
    unfold bound
    linarith
  exact (lt_of_not_ge w).trans (bound_pos z)

theorem eight_number :
    ∀ᶠ k : ℕ in atTop, (857448:ℝ)/1000000*(k:ℝ)^((5:ℝ)/4) < (ramsey 4 k:ℝ) :=
  eight (numeric (a := 30314331/10000000) (by decide) (by norm_num)
    (by norm_num) (by norm_num))

theorem ten_number :
    ∀ᶠ k : ℕ in atTop, (893308:ℝ)/1000000*(k:ℝ)^((5:ℝ)/4) < (ramsey 5 k:ℝ) :=
  ten (numeric (a := 36238983/10000000) (by decide) (by norm_num)
    (by norm_num) (by norm_num))
#print axioms numeric
#print axioms eight_number
#print axioms ten_number
end Bounds555.Star
