import ErdosGraph3.PartiteSecondFinite

/-!
# Size of the shift in the root recurrence

After scaling by n^(1/r) the shift is at most r/n^(1/r²),
and for r ≥ 3 at most r/n^(1/r). Neither estimate involves
the uniformity.
-/

noncomputable section
namespace Bounds1158.Second
open Finset Filter Bounds1158.Matrix Bounds714.Second
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k l : ℕ} {x y z a b c d u v w D M A B L : ℝ}

lemma shift_small (h : 0 < n) (q : 0 < y)
    (w : scale n r 1 * y * scale n r 2 ≤ (n:ℝ)) :
    steady n r * scale n r 1 ≤ (r:ℝ)/y := by
  rw [steady,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) q]
  linarith only [mul_le_mul_of_nonneg_left w (Nat.cast_nonneg r)]

lemma shift_all (h : 0 < n) (p : 2 ≤ r) :
    scale n r 1 * scale n r 2 * scale n r 2 ≤ (n:ℝ) := by
  have u : 0 < r := by omega
  have y := scale_pos h r 1
  have z (i : ℕ) : 1 ≤ scale n r i :=
    Real.one_le_rpow (by exact_mod_cast h : (1:ℝ) ≤ n) (by positivity)
  have i : (scale n r 2)^r = scale n r 1 := by
    rw [step_scale n r 1,Real.rpow_inv_natCast_pow y.le u.ne']
  have l := pow_le_pow_right₀ (z 2) p
  have m := pow_le_pow_right₀ (z 1) p
  rw [i,sq] at l
  rw [root n u,sq] at m
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left l y.le).trans m

lemma shift_large (h : 0 < n) (p : 3 ≤ r) :
    scale n r 1 * scale n r 1 * scale n r 2 ≤ (n:ℝ) := by
  have u : 0 < r := by omega
  have z : 1 ≤ scale n r 1 :=
    Real.one_le_rpow (by exact_mod_cast h : (1:ℝ) ≤ n) (by positivity)
  have m := pow_le_pow_right₀ z p
  rw [root n u,pow_succ,sq] at m
  exact (mul_le_mul_of_nonneg_left (scale_anti h u (by decide : 1 ≤ 2))
    (mul_self_nonneg _)).trans m

#print axioms shift_small
#print axioms shift_all
#print axioms shift_large
end Bounds1158.Second
