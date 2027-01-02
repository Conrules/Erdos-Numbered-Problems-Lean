import ErdosGraph3.LocalSphereWeights

/-!
# The logarithmic factor for all admissible depths

The scale is at least the (h+1)-st root of n. Past the
explicit cutoff, its logarithm absorbs twice the cost of
the triangle bound.
-/

noncomputable section
namespace Bounds667.Sphere
open Finset SimpleGraph Real
open RamseyGaps RamseyGaps.Trace Bounds667
open Bounds544.Shearer (deg deg_add)
open Bounds667.Growth (Floor increase)
open scoped Classical

variable {V : Type} {G : SimpleGraph V} {S A B T U : Finset V}
  {x y z u v w : V} {n N m k p q r t a b d i j h K : ℕ}

lemma enough_log (a : (p+2)^(2*(h+1)) ≤ n) (v : n ≤ (2*d)^(h+1)) :
    log n ≤ 2*((h:ℝ)+1)*(log (2*(d:ℝ)) - log ((p:ℝ)+2)) := by
  have t : (0:ℝ) < n := by exact_mod_cast lt_of_lt_of_le (by positivity) a
  have b := log_le_log (show (0:ℝ) < ((p:ℝ)+2)^(2*(h+1)) by positivity) (by
    exact_mod_cast a : ((p:ℝ)+2)^(2*(h+1)) ≤ n)
  have j := log_le_log t (by exact_mod_cast v : (n:ℝ) ≤ (2*(d:ℝ))^(h+1))
  rw [log_pow] at b j
  push_cast at b j
  linarith only [b,j]

def multiplier (p k h : ℕ) : ℝ := (4*((h:ℝ)+1))^h * factor p k h

theorem raise {d : ℕ} (s : (p+2)^(2*(h+1)) ≤ n)
    (e : d^h ≤ factor (p+2) k h * K) (j : n ≤ (2*d)^(h+1))
    (g : (n:ℝ)*(log (2*(d:ℝ)) - log ((p:ℝ)+2)) ≤ 2*d*(K:ℝ)) :
    ((n:ℝ)*log n)^h ≤ multiplier (p+2) k h * (K:ℝ)^(h+1) := by
  have l := mul_le_mul_of_nonneg_left (enough_log s j) (Nat.cast_nonneg (α := ℝ) n)
  have v := mul_le_mul_of_nonneg_left g (show 0 ≤ 2*((h:ℝ)+1) by positivity)
  have a : (n:ℝ)*log n ≤ 4*((h:ℝ)+1)*(d:ℝ)*K := by linarith only [l,v]
  have b : 1 ≤ (n:ℝ) := by
    exact_mod_cast (le_trans (Nat.one_le_pow _ _ (by omega)) s : 1 ≤ n)
  have w : (d:ℝ)^h ≤ factor (p+2) k h * (K:ℝ) := by exact_mod_cast e
  refine (pow_le_pow_left₀ (mul_nonneg (by positivity) (log_nonneg b)) a h).trans ?_
  rw [mul_pow,mul_pow (4*((h:ℝ)+1)),multiplier,pow_succ (K:ℝ)]
  linarith only [mul_le_mul_of_nonneg_left w
    (show 0 ≤ (4*((h:ℝ)+1))^h*(K:ℝ)^h by positivity)]

#print axioms enough_log
#print axioms raise
end Bounds667.Sphere
