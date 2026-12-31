import ErdosGraph3.HyperRamseyPrice

/-!
# An entropy profile for nonconstant uniformities

Normalise by k times 2 raised to choose(k,r)/(k-r).
The lower bound is uniform over all 1 ≤ r ≤ k-2.
-/

noncomputable section
namespace Bounds562
open Finset Bounds86
open scoped Classical

open Real Filter
variable {r k m n t : ℕ} {x y a b u : ℝ}

def profile (x : ℝ) := (1-x)/exp 1 * exp (-binEntropy x / (1-x))

def normalized (r k : ℕ) : ℝ :=
  (R r k:ℝ) / (k * (2:ℝ)^((k.choose r:ℝ)/(k-r:ℕ)))

lemma entropy_factor (p : 0 < r) (h : r + 2 ≤ k) :
    profile ((r:ℝ)/k)*k ≤ factor (k-r) (k.choose r) / exp 1 := by
  have pk : 0 < k := by omega
  have v : (0:ℝ) < k := by positivity
  have pt : (0:ℝ) < (k-r:ℕ) := by exact_mod_cast (show 0 < k-r by omega)
  have e : 1 - (r:ℝ)/k = ((k-r:ℕ):ℝ)/k := by
    rw [Nat.cast_sub (by omega),sub_div,div_self v.ne']
  have w : -binEntropy ((r:ℝ)/k) / (1-(r:ℝ)/k) ≤
      (term (k-r) (k.choose r) - ((k-r:ℕ):ℝ)) / (k-r:ℕ) := by
    rw [e,div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ pt.le
    unfold term
    linarith only [price p (show r < k by omega),stirling_credit (show 2 ≤ k-r by omega)]
  unfold profile factor
  calc
    _ = ((k-r:ℕ):ℝ)/exp 1 * exp (-binEntropy ((r:ℝ)/k) / (1-(r:ℝ)/k)) := by
      rw [e]
      field_simp
    _ ≤ _ := by
      rw [div_mul_eq_mul_div]
      gcongr

theorem density_bound (p : 0 < r) (h : r + 2 ≤ k) :
    profile ((r:ℝ)/k) < normalized r k := by
  have a : 0 < k := by omega
  have u : 0 < ((k:ℝ)+r-1)/2 := by
    have b : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    linarith [Nat.cast_nonneg (α := ℝ) r]
  rw [normalized,lt_div_iff₀ (by positivity),←mul_assoc]
  refine (mul_le_mul_of_nonneg_right (entropy_factor p h) (by positivity)).trans_lt ?_
  rw [div_mul_eq_mul_div,mul_comm,mul_div_assoc]
  have l := sharp p (show r < k by omega)
  rw [div_mul_eq_mul_div, mul_div_assoc] at l
  exact lt_of_le_of_lt (le_add_of_nonneg_left u.le) l

#print axioms entropy_factor
#print axioms density_bound
end Bounds562
