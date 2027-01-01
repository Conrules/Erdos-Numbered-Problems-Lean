import ErdosGraph3.SplitRamseySize
import Mathlib.Data.Nat.Log

/-!
# From dyadic cuts to a cubic logarithm at every target

The proof uses the actual last radius, and a dyadic target
just above k. All constants and the threshold are explicit
functions of C. The splitting condition is still a hypothesis.
-/

noncomputable section
namespace Bounds562.Split
open Finset Bounds86 Real
open scoped Classical

variable {i j p n q t C : ℕ} {D H R : ℝ}

def K (C : ℕ) : ℝ := 182*((C:ℝ)+2)*(width C:ℝ)+2

lemma K_pos (C : ℕ) : 0 < K C := by unfold K; positivity

lemma depth_log (C p : ℕ) :
    log (depth C (target p) (time (target p) p) p) =
    (C+2:ℝ) * (10*((p:ℝ)+8)+p) * ((p:ℝ)+1) * log 2 := by
  have e : 0 < target p := by have := target_lt p; omega
  have h : 0 < time (target p) p := by unfold time; positivity
  rw [depth,log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  unfold time target
  push_cast
  rw [log_pow,log_pow]
  push_cast
  ring

lemma quadratic (C : ℕ) (h : 1 ≤ p) :
    log (depth C (target p) (time (target p) p) p) ≤ 182*((C:ℝ)+2)*p^2 := by
  have a : (1:ℝ) ≤ p := by exact_mod_cast h
  have l : 10*((p:ℝ)+8)+p ≤ 91*p := by linarith only [a]
  have q : (p:ℝ)+1 ≤ 2*p := by linarith only [a]
  rw [depth_log]
  calc
    _ ≤ ((C:ℝ)+2)*(91*p)*(2*p)*1 := by
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left l (by positivity)) q
        (by positivity) (by positivity)) log_two_le (log_nonneg (by norm_num)) (by positivity)
    _ = _ := by ring

theorem blocks (z : Splitting C) (h : width C ≤ p) {k : ℕ} (v : 1 < k)
    (x : k ≤ target p) : Rado.L 3 k ≤ K C * (p:ℝ)^3 := by
  have a : 1 ≤ p := (by unfold width; omega : 1 ≤ width C).trans h
  have q : (1:ℝ) ≤ p := by exact_mod_cast a
  have t := (ready h).log_bound z v x
  have l := mul_le_mul_of_nonneg_left (quadratic C a)
    (show (0:ℝ) ≤ p*(width C:ℝ) by positivity)
  unfold K
  linarith only [t,l,one_le_pow₀ (n := 3) q]

theorem cubic (z : Splitting C) {k : ℕ} (h : 2^(width C) ≤ k) :
    Rado.L 3 k ≤ (K C / (log 2)^3)*(log k)^3 := by
  have t : 1 < k := lt_of_lt_of_le (one_lt_pow₀ (by decide : 1 < (2:ℕ))
    (by unfold width; omega : width C ≠ 0)) h
  have y := Nat.le_log_of_pow_le (by decide : 1 < 2) h
  have w := blocks z y t (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have v : (2:ℝ)^(Nat.log 2 k) ≤ k := by
    exact_mod_cast Nat.pow_log_le_self 2 (show k ≠ 0 by omega)
  have e := log_le_log (by positivity) v
  rw [log_pow] at e
  have l : 0 < log 2 := log_pos (by norm_num)
  have u := (le_div_iff₀ l).mpr e
  refine w.trans ?_
  rw [div_mul_eq_mul_div,mul_div_assoc,←div_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) u 3) (K_pos C).le

#print axioms depth_log
#print axioms quadratic
#print axioms blocks
#print axioms cubic
end Bounds562.Split
