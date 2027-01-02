import ErdosGraph3.BipartiteRandomBounds

/-!
# One sufficient parameter for simultaneous convergence

The term involving log t is absorbed using log t ≤ 2√t.
This step gives a simple convergence criterion. The preceding
file keeps a sharper numerical estimate.
-/

noncomputable section
namespace Bounds558.Sample
open Finset SimpleGraph Real
open scoped Classical

variable {V I E : Type} {A B : Finset V} {n m k s t j : ℕ} {z x y a b c : ℝ}

open Moment (R forced ceiling)

def parameter (k s t : ℕ) : ℝ := (s:ℝ)^2*(1+log k)/t

lemma term_le (a : 1 ≤ k) (s t : ℕ) : (s:ℝ)^2/t ≤ parameter k s t := by
  have w := log_nonneg (by exact_mod_cast a : (1:ℝ) ≤ k)
  exact div_le_div_of_nonneg_right
    (le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right w)) (by positivity)

lemma one_log (p : 1 ≤ t) : log t ≤ 2*√(t:ℝ) := by
  have e : log t = 2*log √(t:ℝ) := by
    rw [← Nat.cast_ofNat (n:=2),← log_pow,sq_sqrt (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (show 0 < √(t:ℝ) by positivity)]

lemma root_term (p : 1 ≤ t) (a : 1 ≤ k) (s : ℕ) :
    (s:ℝ)*√(t:ℝ)/t ≤ √(parameter k s t) := by
  apply le_sqrt_of_sq_le
  refine le_trans (le_of_eq ?_) (term_le a s t)
  rw [div_pow,mul_pow,sq_sqrt (by positivity)]
  have w : (0:ℝ) < t := by positivity
  field_simp

theorem bound_cost (a : 1 ≤ k) (b : 1 ≤ s) (p : 1 ≤ t) :
    2*cost k s t/t ≤ 4*parameter k s t + 4*√(parameter k s t) := by
  have v : 1 ≤ (s:ℝ)^2 := one_le_pow₀ (by exact_mod_cast b)
  have i := log_nonneg (by exact_mod_cast a : (1:ℝ) ≤ k)
  have h : 2*cost k s t ≤
      4*((s:ℝ)^2*(1+log k))+4*((s:ℝ)*√(t:ℝ)) := by
    rw [cost,log_mul (by positivity) (by positivity),log_pow]
    linarith only [mul_le_mul_of_nonneg_left (one_log p) (Nat.cast_nonneg s),
      mul_le_mul_of_nonneg_right v i,sq_nonneg (s:ℝ)]
  have d := div_le_div_of_nonneg_right h (show 0 ≤ (t:ℝ) by positivity)
  rw [add_div,mul_div_assoc (4:ℝ),mul_div_assoc (4:ℝ)] at d
  exact d.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (root_term p a s) (by norm_num : (0:ℝ) ≤ 4)) _)

#print axioms term_le
#print axioms one_log
#print axioms root_term
#print axioms bound_cost
end Bounds558.Sample
