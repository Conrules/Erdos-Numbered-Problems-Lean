import ErdosGraph3.SkewEntropyPrice
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A quadratic estimate for changing a tolerance

Bound the relative entropy remainder by the elementary
chi-squared estimate and use a lower tangent for the log odds.
-/

noncomputable section
namespace Bounds563.Entropy
open Finset Real Filter Bounds563 Bounds563.Select
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {X Y S T U P Q A B : Finset V} {x y : V}
  {a b k j m n r s t w : ℕ} {α β c d p q u v z : ℝ}

lemma upper_kl (h : 0 < p) (q : p < 1) (a : 0 < α) (b : α < 1) :
    rate p ≤ rate α + (α-p)*(log (1-α)-log α) + (p-α)^2/(α*(1-α)) := by
  have f : 0 < 1-p := by linarith
  have g : 0 < 1-α := by linarith
  have t := log_le_sub_one_of_pos (div_pos h a)
  have s := log_le_sub_one_of_pos (div_pos f g)
  rw [log_div h.ne' a.ne'] at t
  rw [log_div f.ne' g.ne'] at s
  have e : p*(p/α-1)+(1-p)*((1-p)/(1-α)-1) = (p-α)^2/(α*(1-α)) := by
    field_simp
    ring
  rw [rate,rate,log_form,log_form]
  linarith only [e,mul_le_mul_of_nonneg_left t h.le,mul_le_mul_of_nonneg_left s f.le]

lemma log_odds (a : 0 < α) (b : α < 1/2) :
    2*(1-2*α) ≤ log (1-α)-log α := by
  have f : 0 < 1-α := by linarith
  have l := sum_range_le_log_div (by linarith : 0 ≤ 1-2*α) (by linarith) 1
  have e : (1+(1-2*α))/(1-(1-2*α)) = (1-α)/α := by
    rw [div_eq_div_iff (by linarith) a.ne']
    ring
  rw [e,log_div f.ne' a.ne'] at l
  norm_num at l
  linarith only [l]
#print axioms upper_kl
#print axioms log_odds
end Bounds563.Entropy
