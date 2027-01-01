import ErdosGraph3.PairStarHigh

/-!
# Quadratic tolerance for balanced merges

Use tolerance (2k^2-1)b on a block of k leaves. A merge has
positive and negative Gram thresholds (4k^2-1)b and (4k^2+1)b.
The ratio is bounded by exp(-1/n^2) up to n leaves. A higher
odd moment therefore keeps the failure probability small.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

def tol (k : ℕ) (b : ℝ) := (2*(k:ℝ)^2-1)*b

lemma tol_one (b : ℝ) : tol 1 b = b := by norm_num [tol]

lemma tol_pos (h : 1 ≤ k) (v : 0 ≤ b) : 0 ≤ tol k b := by
  have e : (1:ℝ) ≤ k := by exact_mod_cast h
  exact mul_nonneg (by nlinarith only [e]) v

lemma tol_add (k : ℕ) (b : ℝ) : tol (k+k) b = 4*tol k b+3*b := by
  unfold tol
  push_cast
  ring

lemma ratio (h : 1 ≤ k) (j : k+k ≤ n) (v : 0 < b) :
    (2*tol k b+b)/(2*tol k b+3*b) ≤ exp (-1/(n:ℝ)^2) := by
  have e : (1:ℝ) ≤ k := by exact_mod_cast h
  have g : (k:ℝ)+k ≤ n := by exact_mod_cast j
  have t : 0 < (n:ℝ) := by linarith only [e,g]
  have l := tol_pos h v.le
  refine le_trans ?_ (add_one_le_exp _)
  have w : (4*(k:ℝ)^2+1)*b ≤ 2*(n:ℝ)^2*b := by
    have z := pow_le_pow_left₀ (show (0:ℝ) ≤ k+k by positivity) g 2
    exact mul_le_mul_of_nonneg_right (by nlinarith only [e,z]) v.le
  rw [div_le_iff₀ (by positivity),add_mul,one_mul,←sub_le_iff_le_add,
    div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  unfold tol
  linarith only [w]

lemma attenuate (h : 1 ≤ k) (j : k+k ≤ n) (v : 0 < b) (p : ℕ) :
    ((2*tol k b+b)/(2*tol k b+3*b))^p ≤ exp (-(p:ℝ)/(n:ℝ)^2) := by
  have l := tol_pos h v.le
  refine (pow_le_pow_left₀ (by positivity) (ratio h j v) p).trans_eq ?_
  rw [←exp_nat_mul,←mul_div_assoc,mul_neg_one]

def unitError (n p : ℕ) (L H b : ℝ) :=
  2 * (exp (-(p:ℝ)/(n:ℝ)^2) + ((top n L+1)/b)^p * noise n L H b)

lemma noise_nonneg (n : ℕ) (L H : ℝ) (v : 0 < b) : 0 ≤ noise n L H b := by
  unfold noise
  positivity

lemma unit_nonneg (n p : ℕ) (L H : ℝ) (v : 0 < b) : 0 ≤ unitError n p L H b := by
  have := noise_nonneg n L H v
  unfold unitError top
  positivity

#print axioms tol_add
#print axioms ratio
#print axioms attenuate
end Bounds562.Star
