import ErdosGraph3.PartiteScale

/-!
# An explicit error with geometric decay

Taking the r-th root contracts the relative error by a factor
of at least r. Each later additive shift costs at most the cost
in the first step from two parts to three.
-/

noncomputable section
namespace Bounds1158
open Finset Filter Bounds1157 Bounds1157.Links
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n r s t u v : ℕ} {ε δ C : ℝ}


lemma tangent (p : 0 < r) {y a : ℝ} (z : 0 ≤ y) (q : 0 ≤ a) (i : y ≤ 1+a) :
    y^((r:ℝ)⁻¹) ≤ 1+a/r := by
  rw [Real.rpow_inv_le_iff_of_pos z (by positivity) (by positivity),Real.rpow_natCast]
  have b := one_add_mul_le_pow (show -2 ≤ a/(r:ℝ) by
    have : 0 ≤ a/(r:ℝ) := by positivity
    linarith) r
  rw [mul_div_cancel₀ _ (by positivity : (r:ℝ) ≠ 0)] at b
  exact i.trans b

def steady (n r : ℕ) := (r:ℝ) * scale n r 2 / n

def error (n r j : ℕ) :=
  initialError n r / (r:ℝ)^j + (1-((r:ℝ)^j)⁻¹)*steady n r

lemma steady_nonneg (n r : ℕ) : 0 ≤ steady n r := by unfold steady scale; positivity

lemma error_nonneg (n j : ℕ) (p : 0 < r) : 0 ≤ error n r j := by
  have l := initial_nonneg n r
  have b := steady_nonneg n r
  have i : 1 ≤ (r:ℝ)^j := one_le_pow₀ (by exact_mod_cast p)
  have z := sub_nonneg.mpr (inv_le_one_of_one_le₀ i)
  unfold error
  positivity

lemma error_step (p : 0 < r) (h : 0 < n) (j : ℕ) :
    shift n r * scale n r (j+2) + error n r j / r ≤ error n r (j+1) := by
  refine (add_le_add_left (mul_le_mul_of_nonneg_left (scale_anti h p
    (show 2 ≤ j+2 by omega)) (shift_nonneg n r)) _).trans_eq ?_
  unfold error steady shift
  rw [Nat.cast_sub p,Nat.cast_one,pow_succ]
  field_simp
  ring

#print axioms tangent
#print axioms error_nonneg
#print axioms error_step
end Bounds1158
