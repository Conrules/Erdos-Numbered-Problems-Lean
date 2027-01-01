import ErdosGraph3.EarlyRamseyParameters

/-!
# Evaluating the exponent of the residual upper bound

With a fixed number s of cuts, the residual contribution to
the iterated logarithm per vertex is at most a constant times
(s+3)^2 / 2^s. This factor can be made arbitrarily small by
increasing the fixed number of cuts.
-/

noncomputable section
namespace Bounds562.Early
open Finset Bounds86 Real Split
open scoped Classical

variable {s i j n q C N t : ℕ} {L R D H : ℝ} {P : Plan s L}

def coeff (C : ℕ) := 50*((C:ℝ)+2)*(width C:ℝ)+3

lemma coeff_pos (C : ℕ) : 0 < coeff C := by unfold coeff; positivity

lemma log_hundred : log 100 ≤ 7 := by
  have u := log_le_log (by norm_num : (0:ℝ) < 100) (show (100:ℝ) ≤ 2^7 by norm_num)
  rw [log_pow,Nat.cast_ofNat] at u
  linarith only [u,log_two_le]

lemma scale_log (j s : ℕ) :
    log (scale j s) = log 100+(((s:ℝ)+1)*(j+s)+(s+3:ℝ)*2^j)*log 2 := by
  unfold scale
  push_cast
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity)]
  simp only [log_pow]
  push_cast
  ring

lemma scale_upper (j s : ℕ) :
    log (scale j s) ≤ 7 + (s+1:ℝ)*(j+s) + (s+3:ℝ)*2^j := by
  rw [scale_log]
  linarith only [log_hundred,mul_le_of_le_one_right
    (by positivity : (0:ℝ) ≤ (s+1:ℝ)*(j+s)+(s+3:ℝ)*2^j) log_two_le]

lemma depth_upper (C : ℕ) (e : s ≤ j) :
    log (depth C (2^(j+s)) (scale j s ^ 10) s) ≤
      ((C:ℝ)+2) * (50*(s+3:ℝ)*2^j) := by
  have g := scale_pos j s
  rw [depth,log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow]
  push_cast
  rw [log_pow,log_pow]
  push_cast
  have u : (j:ℝ) ≤ 2^j := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  have w : (s:ℝ) ≤ j := by exact_mod_cast e
  have y : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have v : ((j:ℝ)+s) * log 2 ≤ 2*2^j := by
    linarith only [u,w,mul_le_of_le_one_right (show 0 ≤ (j:ℝ)+s by positivity) log_two_le]
  have a : (s+1:ℝ)*(j+s) ≤ (s+1:ℝ)*(2*2^j) :=
    mul_le_mul_of_nonneg_left (by linarith only [u,w]) (by positivity)
  have z : 10*log (scale j s) + s*((j:ℝ)+s)*log 2 ≤ 50*(s+3:ℝ)*2^j := by
    linarith only [scale_upper j s,a,y,mul_le_mul_of_nonneg_left v (Nat.cast_nonneg s),
      show 0 ≤ (s:ℝ)*2^j by positivity]
  linarith only [mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ (C:ℝ)+2)]

theorem prefix_bound (z : Prefix C s j) (e : s ≤ j) (h : width C ≤ j) :
    Rado.L 3 (2^(j+s)) ≤ coeff C * (s+3:ℝ)^2 * 2^j := by
  have u := (configure (s := s) h).log_bound z
  have x := mul_le_mul_of_nonneg_left (depth_upper C e)
    (show 0 ≤ (s+1:ℝ)*(width C:ℝ) by positivity)
  have a : 1 ≤ (s+3:ℝ)^2 * 2^j :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [Nat.cast_nonneg (α := ℝ) s]))
      (one_le_pow₀ (by norm_num))
  unfold coeff
  linarith only [u,x,a,show 0 ≤ ((C:ℝ)+2)*(width C:ℝ)*(s+3)*2^j by positivity]

#print axioms scale_log
#print axioms depth_upper
#print axioms prefix_bound
end Bounds562.Early
