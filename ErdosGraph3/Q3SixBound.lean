import ErdosGraph3.Q3Heavy

/-!
# An affine estimate for C₆-free bipartite graphs

A single positive parameter w can be used for all neighbourhood pairs.
The form below is linear in the two orders and their product, so summing
over pairs retains the correct exponent without regularization.
-/

noncomputable section
namespace Bounds567.Cube
open Finset Real
open scoped Classical

variable {V : Type*} {A B : Finset V} {E F : V → V → Prop} {p q : V × V}

lemma cubic {e z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w)
    (cap : e^3 ≤ 128*z^2) : e*w ≤ 8*(w^3+z) := by
  by_contra! bad
  have a := pow_lt_pow_left₀ bad (by positivity) (by decide : 3 ≠ 0)
  have u : z^2*w^3 ≤ (w^3+z)^3 := by
    rw [pow_succ (w^3+z)]
    exact mul_le_mul (pow_le_pow_left₀ hz (by linarith [pow_nonneg hw 3]) _)
      (by linarith) (pow_nonneg hw _) (sq_nonneg _)
  linarith only [a,mul_le_mul_of_nonneg_right cap (pow_nonneg hw 3),u,
    show 0 ≤ (w^3+z)^3 by positivity]

lemma both_bound (h : NoSix E A B) (f : NoFour E A B) {w : ℝ} (hw : 0 ≤ w) :
    (#(grid E A B):ℝ)*w ≤ 8 * (((#A:ℝ) + #B)*w + w^3 + #A * (#B:ℝ)) := by
  let e := #(grid E A B)
  have one : (0:ℝ) ≤ w^3 + #A * (#B:ℝ) := by positivity
  by_cases ha : 8 * #A ≤ e
  · by_cases hb : 8 * #B ≤ e
    · have r : e^3 ≤ 128 * (#A * #B)^2 := by
        have u := (path_lower ha hb).trans (Nat.mul_le_mul_left _ (few_paths h f))
        unfold e
        linarith only [u]
      have b := cubic (e := e) (z := (#A:ℝ) * #B) (by positivity) hw (by exact_mod_cast r)
      change (e:ℝ) * w ≤ _
      linarith only [b,show 0 ≤ ((#A:ℝ) + #B)*w by positivity]
    · have a : (e:ℝ) < 8*(#B:ℝ) := by exact_mod_cast lt_of_not_ge hb
      change (e:ℝ) * w ≤ _
      linarith only [one,mul_le_mul_of_nonneg_right a.le hw,show 0 ≤ (#A:ℝ)*w by positivity]
  · have a : (e:ℝ) < 8*(#A:ℝ) := by exact_mod_cast lt_of_not_ge ha
    change (e:ℝ) * w ≤ _
    linarith only [one,mul_le_mul_of_nonneg_right a.le hw,show 0 ≤ (#B:ℝ)*w by positivity]

theorem NoSix.bound (h : NoSix E A B) {w : ℝ} (hw : 0 ≤ w) :
    (#(grid E A B):ℝ)*w ≤ 16 * (((#A:ℝ) + #B)*w + w^3 + #A * (#B:ℝ)) := by
  obtain ⟨F,g,f,k⟩ := h.half
  have a : (#(grid E A B):ℝ) ≤ 2 * (#(grid F A B):ℝ) := by exact_mod_cast k
  linarith only [both_bound g f hw,mul_le_mul_of_nonneg_right a hw]

#print axioms both_bound
#print axioms NoSix.bound
end Bounds567.Cube
