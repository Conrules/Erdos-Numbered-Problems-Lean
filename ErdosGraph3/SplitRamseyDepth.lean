import ErdosGraph3.SplitRamseyHypothesis

/-!
# Explicit weighted descent parameters

Start at t^(C+2), then multiply by n^(C+2) for each additional
level. Multiplying by a power of n rather than a power of t at
each level keeps the logarithm of the depth quadratic in log n.
-/

noncomputable section
namespace Bounds562.Split
open Finset Bounds86 Real
open scoped Classical

variable {i j p n q t C : ℕ} {D H R : ℝ}

def depth (C n t i : ℕ) := (t:ℝ)^(C+2) * ((n:ℝ)^(C+2))^i

lemma depth_incr (np : 1 ≤ n) (v : i ≤ j) : depth C n t i ≤ depth C n t j := by
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (one_le_pow₀ (show (1:ℝ) ≤ n by exact_mod_cast np)) v)
    (by positivity)

lemma depth_bound (np : 1 ≤ n) (tp : 1 ≤ t) :
    (t:ℝ)^C ≤ depth C n t i ∧ (t:ℝ)^2 ≤ depth C n t i := by
  have h : (1:ℝ) ≤ t := by exact_mod_cast tp
  have a : (t:ℝ)^(C+2) ≤ depth C n t i := by
    simpa [depth] using (depth_incr (C := C) (t := t) np (Nat.zero_le i))
  exact ⟨(pow_le_pow_right₀ h (by omega)).trans a,(pow_le_pow_right₀ h (by omega)).trans a⟩

lemma depth_t (np : 1 ≤ n) (tp : 1 ≤ t) : (t:ℝ) ≤ depth C n t i := by
  have l : (1:ℝ) ≤ t := by exact_mod_cast tp
  have a := (depth_bound (C := C) (i := i) np tp).2
  exact le_trans (by nlinarith only [l]) a

lemma log_two_le : log 2 ≤ 1 := by
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem depth_step (np : 2 ≤ n) (tp : 1 ≤ t) :
    depth C n t i + extra C n t (depth C n t i) + log 2 ≤ depth C n t (i+1) := by
  have a : (2:ℝ) ≤ n := by exact_mod_cast np
  have b : (1:ℝ) ≤ t := by exact_mod_cast tp
  have l : 1 ≤ depth C n t i := b.trans (depth_t (by omega) tp)
  have w := (depth_bound (C := C) (i := i) (by omega : 1 ≤ n) tp).1
  have e : (1:ℝ) ≤ (n:ℝ)^C := one_le_pow₀ (by linarith only [a])
  have z : (n:ℝ)^C+3 ≤ (n:ℝ)^(C+2) := by
    rw [pow_add]
    nlinarith only [e,show (4:ℝ) ≤ (n:ℝ)^2 by nlinarith only [a]]
  have j : depth C n t (i+1) = depth C n t i * (n:ℝ)^(C+2) := by
    unfold depth
    rw [pow_succ _ i,mul_assoc]
  rw [j,extra]
  linarith only [mul_le_mul_of_nonneg_left z (zero_le_one.trans l),l,w,log_two_le]

lemma err_pos (t : ℕ) : 0 ≤ err t := by unfold err; positivity

theorem start_bound (np : 1 ≤ n) (tp : 100 ≤ t) :
    exp (-depth C n t 0) ≤ err t := by
  have a : (100:ℝ) ≤ t := by exact_mod_cast tp
  have j : (1:ℝ) ≤ 100*t := by linarith only [a]
  have h : 100*log (100*t) ≤ depth C n t 0 := by
    have e := log_le_sub_one_of_pos (show 0 < (t:ℝ)/2 by linarith only [a])
    rw [log_div (by linarith only [a]) (by norm_num)] at e
    have s : (100:ℝ)*t ≤ (t:ℝ)^2 := by nlinarith only [a]
    have l := log_le_log (show 0 < (100:ℝ)*t by linarith only [j]) s
    rw [log_pow,Nat.cast_ofNat] at l
    linarith only [l,e,log_two_le,s,(depth_bound (i := 0) (C := C) np (by omega : 1 ≤ t)).2]
  unfold err
  rw [exp_neg]
  apply inv_anti₀ (by positivity)
  rw [←Real.log_le_iff_le_exp (by positivity),log_pow]
  norm_num
  exact h

#print axioms depth_step
#print axioms start_bound
end Bounds562.Split
