import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Numerical consequences of the rectangular estimate

Set t=k+1+x and u=x-b. The lower and upper moments imply
kg < k^2 + u^2 + 1 for the integral rank g. In particular
kg <= k^2 + x^2. If (k^2 + x^2)^2 <= k^3 t this contradicts
the lower bound g^2 > kt.
-/

namespace Bounds558.Width

theorem product_estimate {k t s : ℚ} (hk : 3 ≤ k) (ht : 4 ≤ t)
    (hs : s = t*(k-1)+1) : s*(s+1) ≤ (k-1)*k*t^2 := by
  have a : (0:ℚ) ≤ (k-1)*t := mul_nonneg (by linarith) (by linarith)
  have f := mul_le_mul_of_nonneg_left ht a
  have g := mul_le_mul_of_nonneg_right (show (2:ℚ) ≤ k-1 by linarith)
    (show 0 ≤ t by linarith)
  rw [hs]
  linarith only [f,g,ht]

theorem short {k t u s l h g : ℚ} (hk : 3 ≤ k) (ht : 4 ≤ t) (tk : k < t)
    (hu : 1 ≤ u) (uk : u ≤ k) (hs : s = t*(k-1)+1)
    (hl : k*t ≤ l) (ll : l ≤ k*t+1) (hh : (k-1)*l ≤ h)
    (ng : 0 ≤ k+u-g)
    (e : h*(l*((t*(k+u)-l)*(2*l-t*(k+u)))) ≤
        s*(l^2*(s+1)*(k+u-g))) : k*g < k^2+u^2+1 := by
  have kp : 0 < k-1 := by linarith
  have tp : 0 < t := by linarith
  have lp : 0 < l := lt_of_lt_of_le (mul_pos (by linarith) tp) hl
  have x : 0 ≤ t*u-1 := by nlinarith
  have y : 0 ≤ t*(k-u) := mul_nonneg tp.le (sub_nonneg.mpr uk)
  have d : t*u-1 ≤ t*(k+u)-l := by linarith
  have b : t*(k-u) ≤ 2*l-t*(k+u) := by linarith
  have a := mul_le_mul d b y (x.trans d)
  have p := mul_le_mul hh (mul_le_mul_of_nonneg_left a lp.le)
    (mul_nonneg lp.le (mul_nonneg x y)) ((mul_pos kp lp).le.trans hh)
  have q := mul_le_mul_of_nonneg_right (product_estimate hk ht hs)
    (mul_nonneg (sq_nonneg l) ng)
  have f : (t*u-1)*(k-u) ≤ k*t*(k+u-g) := by
    apply le_of_mul_le_mul_left _ (show 0 < (k-1)*l^2*t by positivity)
    linarith only [p,e,q]
  apply lt_of_mul_lt_mul_left _ tp.le
  linarith only [f,hu,tk]

theorem squeeze {k t s l x g u : ℕ}
    (kp : 3 ≤ k) (xt : t = k+1+x)
    (h : (k^2+x^2)^2 ≤ k^3*t)
    (hs : s+1 ≤ k*t) (hl : k*t ≤ l) (ux : u ≤ x)
    (lb : l^2 ≤ s*g^2) (ub : k*g < k^2+u^2+1) : False := by
  have gp : 0 < g := by
    by_contra! no
    have w : g = 0 := by omega
    rw [w,show (0:ℕ)^2 = 0 by decide,mul_zero] at lb
    have p : 0 < l := lt_of_lt_of_le (Nat.mul_pos (by omega) (by omega)) hl
    exact (not_le.mpr (pow_pos p 2)) lb
  have first : (k*t)^2 < k*t*g^2 :=
    (Nat.pow_le_pow_left hl 2).trans_lt (lb.trans_lt
      (Nat.mul_lt_mul_of_pos_right hs (pow_pos gp 2)))
  have gl : k*t < g^2 := by
    rw [sq] at first
    exact Nat.lt_of_mul_lt_mul_left first
  have last : k*g ≤ k^2+x^2 :=
    (Nat.le_of_lt_succ ub).trans (Nat.add_le_add_left (Nat.pow_le_pow_left ux 2) _)
  have over := (Nat.pow_le_pow_left last 2).trans h
  have v := Nat.mul_lt_mul_of_pos_left gl (pow_pos (show 0 < k by omega) 2)
  linarith only [v,over]

#print axioms short
#print axioms squeeze
end Bounds558.Width
