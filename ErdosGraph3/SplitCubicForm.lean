import ErdosGraph3.SplitCubicYoung

/-!
# Homogeneous cubic trace bounds

Optimize the two scales in the trace inequality. Both the
degenerate and nondegenerate Gram matrices are allowed.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

theorem optimize {a b m : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (f : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 3*x*y^2*m ≤ x^3*a + 2*y^3*b) :
    m^3 ≤ a*b^2 := by
  rcases hb.eq_or_lt with h|h
  · rw [← h] at f ⊢
    rcases hm.eq_or_lt with e|e
    · simp [← e]
    let y := a/m+1
    have y₁ : 1 ≤ y := le_add_of_nonneg_left (div_nonneg ha hm)
    have y₂ : y*m = a+m := by unfold y; rw [add_mul,div_mul_cancel₀ _ e.ne',one_mul]
    have j := mul_le_mul_of_nonneg_right (le_self_pow₀ y₁ (by decide : (2:ℕ) ≠ 0)) hm
    linarith only [f 1 y zero_le_one (zero_le_one.trans y₁),j,y₂,e,ha]
  apply le_of_mul_le_mul_left _ h
  linarith only [f b m hb hm]

theorem form_scaled (A : Matrix X Y ℝ) (B : Matrix X Z ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    3*x*y^2*form A B ≤ x^3*T A + 2*y^3*T B := by
  have h := young ((root_psd A).smul hx) ((root_psd B).smul hy)
  simp only [Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,root_sq] at h
  rw [form_eq,T,T]
  linarith only [h]

theorem form_cube (A : Matrix X Y ℝ) (B : Matrix X Z ℝ) :
    form A B ^ 3 ≤ T A * T B ^ 2 :=
  optimize (T_pos A) (T_pos B) (form_pos A B) fun _ _ => form_scaled A B

#print axioms optimize
#print axioms form_scaled
#print axioms form_cube
end Bounds562.Cubic
