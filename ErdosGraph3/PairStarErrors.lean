import ErdosGraph3.PairStarScales

/-!
# Paying for every merge and the final upper bound

The number of internal vertices of a tree with n leaves is
n-1. The choice of exponent dominates both the odd power of
the cap on an exceptional set and the attenuated regular term.
-/

noncomputable section
namespace Bounds562.Star
open Finset Real Split
open scoped Classical

variable {a b d c e L M A B H R δ ε η : ℝ} {p n m k : ℕ}

lemma upper_error (v : 0 < b) (w : b ≤ 1) (h : 0 ≤ L) (y : budget n L b R ≤ H) :
    noise n L H b ≤ exp (-reserve n R) := by
  apply (noise_cap n v L H).trans
  rw [exp_le_exp]
  unfold budget at y
  linarith only [y,mul_nonneg (Nat.cast_nonneg (α := ℝ) (power n R)) (loss_nonneg n v w h)]

lemma amplified (v : 0 < b) (h : 0 ≤ L) (y : budget n L b R ≤ H) :
    ((top n L+1)/b)^(power n R) * noise n L H b ≤ exp (-reserve n R) := by
  have u : 0 ≤ (top n L+1)/b := by unfold top; positivity
  apply (mul_le_mul (pow_le_pow_left₀ u (loss_cap n v h) (power n R))
    (noise_cap n v L H) (noise_nonneg n L H v) (by positivity)).trans
  rw [←exp_nat_mul,←exp_add,exp_le_exp]
  unfold budget at y
  linarith only [y]

lemma unit_small (v : 0 < b) (h : 0 ≤ L) (y : budget n L b R ≤ H) (g : 1 ≤ n) :
    unitError n (power n R) L H b ≤ 4*exp (-reserve n R) := by
  unfold unitError
  linarith only [amplified v h y,power_high g R]

lemma all_errors (n : ℕ) (R : ℝ) :
    exp (-reserve n R) + (n-1:ℝ)*(4*exp (-reserve n R)) ≤ exp (-R) := by
  have a : (4:ℝ) ≤ exp 4 := by linarith only [add_one_le_exp 4]
  have t := add_one_le_exp (n:ℝ)
  have e : 1+((n:ℝ)-1)*4 ≤ exp (n+4) := by
    rw [exp_add]
    nlinarith only [a,t,Nat.cast_nonneg (α := ℝ) n]
  have l := mul_le_mul_of_nonneg_right e (exp_pos (-reserve n R)).le
  rw [←exp_add,show n+4+ -reserve n R = -R by unfold reserve; ring] at l
  linarith only [l]

theorem total (w : Range n L δ b) (g : 1 ≤ n) (y : budget n L b R ≤ H) :
    noise n L H b + (n-1:ℝ)*unitError n (power n R) L H b ≤ exp (-R) := by
  have a : (1:ℝ) ≤ n := by exact_mod_cast g
  exact (add_le_add (upper_error w.bpos w.small w.cap y)
    (mul_le_mul_of_nonneg_left (unit_small w.bpos w.cap y g)
      (sub_nonneg.mpr a))).trans (all_errors n R)

#print axioms amplified
#print axioms total
end Bounds562.Star
