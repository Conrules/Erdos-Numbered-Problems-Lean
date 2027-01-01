import ErdosGraph3.SplitRamseyDepth

/-!
# A common upper budget for changing laws

Although the cost contains the logarithm of the largest radius,
the recursion can use a fixed power of the largest depth as its
multiplier. Width depends on the numerical exponent C alone.
-/

noncomputable section
namespace Bounds562.Split
open Finset Bounds86 Real
open scoped Classical

variable {i j p n q t C : ℕ} {D H R : ℝ}

def height (C t : ℕ) (D : ℝ) := (t:ℝ)^2 * cap C t D + D + log 2

def width (C : ℕ) := (2*C+4)*C+1

def radius (C : ℕ) (D : ℝ) (i : ℕ) := (D^(width C))^i

lemma radius_one (C i : ℕ) (h : 1 ≤ D) : 1 ≤ radius C D i :=
  one_le_pow₀ (one_le_pow₀ h)

lemma radius_le (C : ℕ) (h : 1 ≤ D) (u : i ≤ p) :
    radius C D i ≤ radius C D p :=
  pow_le_pow_right₀ (one_le_pow₀ h) u

lemma radius_log (C i : ℕ) (D : ℝ) :
    log (radius C D i) = i*(width C:ℝ)*log D := by
  rw [radius,log_pow,log_pow,mul_assoc]

lemma log_cost (h : 1 ≤ D) (u : (p:ℝ) ≤ D) (v : (width C:ℝ) ≤ D) :
    log (2+radius C D p) ≤ 2+D^3 := by
  have a := radius_one C p h
  have b := log_le_log (by linarith only [a] : 0 < 2+radius C D p)
    (by linarith only [a] : 2+radius C D p ≤ 3*radius C D p)
  rw [log_mul (by norm_num) (by linarith only [a]),radius_log _ _ D] at b
  have m := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  have d := log_le_sub_one_of_pos (show 0 < D by linarith only [h])
  have t : (p:ℝ)*(width C:ℝ)*log D ≤ D*D*D :=
    mul_le_mul (mul_le_mul u v (by positivity) (zero_le_one.trans h))
      (by linarith only [d]) (log_nonneg h) (by positivity)
  linarith only [b,m,t]

lemma height_cost (h : 100 ≤ D) (v : (t:ℝ) ≤ D) :
    (t:ℝ)^2 * cap C t D ≤ D^(2*C+2) := by
  have a : 0 ≤ D := by linarith only [h]
  have j : 100+t+D ≤ D^2 := by nlinarith only [h,v]
  have b := pow_le_pow_left₀ (by positivity) j C
  unfold cap
  rw [pow_add,pow_mul,mul_comm ((D^2)^C)]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) v 2) b (by positivity) (by positivity)

theorem law_scale (h : 100 ≤ D) (v : (t:ℝ) ≤ D)
    (y : (p:ℝ) ≤ D) (w : (width C:ℝ) ≤ D) :
    100+t+D+height C t D+log (2+radius C D p) ≤ D^(2*C+4) := by
  have u : 1 ≤ D := by linarith only [h]
  have a := log_cost u y w
  have b := height_cost (C := C) h v
  have c : D^(2*C+2) ≤ D^(2*C+3) := pow_le_pow_right₀ u (by omega)
  have d : D^3 ≤ D^(2*C+3) := pow_le_pow_right₀ u (by omega)
  have e : D ≤ D^(2*C+3) := by simpa using pow_le_pow_right₀ u (show 1 ≤ 2*C+3 by omega)
  have f := mul_le_mul_of_nonneg_left h (show 0 ≤ D^(2*C+3) by positivity)
  rw [show 2*C+4 = 2*C+3+1 by rfl,pow_succ _ (2*C+3),height]
  linarith only [a,b,c,d,e,f,h,v,log_two_le]

lemma height_le (C t : ℕ) (h : 1 ≤ D) : D ≤ height C t D := by
  unfold height cap
  have hl := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) hl

theorem radius_step (h : 100 ≤ D) (v : (t:ℝ) ≤ D)
    (y : (p:ℝ) ≤ D) (w : (width C:ℝ) ≤ D) (i : ℕ) :
    radius C D i + changeCost C t D (height C t D) (radius C D p) (radius C D i) ≤
      radius C D (i+1) := by
  have u : 1 ≤ D := by linarith only [h]
  have a := law_scale h v y w
  have b := height_le C t u
  have e := radius_one C p u
  have l : 0 ≤ log (2+radius C D p) := log_nonneg (by linarith only [e])
  have k := pow_le_pow_left₀ (by linarith only [h,b,l,show (0:ℝ) ≤ t by positivity]) a C
  have r : 1 ≤ (D^(2*C+4))^C := one_le_pow₀ (one_le_pow₀ u)
  have s := mul_le_mul_of_nonneg_left h (zero_le_one.trans r)
  have g : D^(width C) = (D^(2*C+4))^C*D := by rw [width,pow_succ,pow_mul]
  rw [changeCost,show radius C D (i+1) = radius C D i * D^(width C) from pow_succ _ i,
    ←mul_one (radius C D i),mul_assoc,one_mul,←mul_add,mul_one]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (radius_one C i u))
  rw [g]
  linarith only [k,r,s]

#print axioms radius_step
#print axioms radius_log
#print axioms log_cost
#print axioms height_cost
#print axioms law_scale
end Bounds562.Split
