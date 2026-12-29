import ErdosGraph3.SixPrimeError

/-!
# Two upper estimates and one lower estimate

Apply the factorial weight twice at the lower end 540m,
leaving only a 15m remainder. At 660m one application
from below suffices. This gives a strictly positive difference
between the prime logarithm sums for m ≥ 90000.
-/

noncomputable section
namespace Bounds766.Interval
open Finset Real Chebyshev Filter
open ArithmeticFunction hiding log id
open scoped Classical

variable {m n d N : ℕ}

lemma log_scale (pn : 0 < n) (u : n ≤ 660*m) :
    1 + log (n:ℝ) ≤ 52*√m := by
  have t : (n:ℝ) ≤ 660*m := by exact_mod_cast u
  have e := Real.sq_sqrt (show 0 ≤ (m:ℝ) by positivity)
  have b : √n ≤ 26*√m := Real.sqrt_le_iff.mpr
    ⟨by positivity,by nlinarith [show 0 ≤ (m:ℝ) by positivity]⟩
  linarith only [b,small_log (show 0 < (n:ℝ) by positivity)]

lemma upper_block (pm : 0 < m) :
    θ (540*m:ℕ) ≤ slope*(18*m) + slope*(3*m) + log 4*(15*m) + 280*√m := by
  have a := upper_psi (18*m)
  have b := upper_psi (3*m)
  have l := theta_le_psi (540*m:ℕ)
  have h := (q_growth (show 0 < 18*m by omega)).2
  have k := (q_growth (show 0 < 3*m by omega)).2
  have t := log_scale (m := m) (n := 30*(18*m)) (by omega) (by omega)
  have u := log_scale (m := m) (n := 30*(3*m)) (by omega) (by omega)
  have r := power_error (show 1 ≤ ((15*m:ℕ):ℝ) by exact_mod_cast (show 1 ≤ 15*m by omega))
  have c := theta_le_log4_mul_x (show 0 ≤ ((15*m:ℕ):ℝ) by positivity)
  have y : √((15*m:ℕ):ℝ) ≤ 4*√m := by
    apply Real.sqrt_le_iff.mpr
    push_cast
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt (show 0 ≤ (m:ℝ) by positivity)]⟩
  rw [show (30*(18*m)) = 540*m by omega,show 5*(18*m) = 90*m by omega] at a
  rw [show 30*(3*m) = 90*m by omega,show 5*(3*m) = 15*m by omega] at b
  push_cast at h k t u r y c l a b ⊢
  linarith only [a,b,l,h,k,t,u,r,c,y]

lemma lower_block (pm : 0 < m) :
    slope*(22*m) - 624*√m ≤ θ (660*m:ℕ) := by
  have a := lower_psi (22*m)
  rw [show 30*(22*m) = 660*m by omega] at a
  have h := (q_growth (show 0 < 22*m by omega)).1
  have t := log_scale (m := m) (n := 30*(22*m)) (by omega) (by omega)
  have r := power_error (show 1 ≤ ((660*m:ℕ):ℝ) by exact_mod_cast (show 1 ≤ 660*m by omega))
  have y : √((660*m:ℕ):ℝ) ≤ 26*√m := by
    apply Real.sqrt_le_iff.mpr
    push_cast
    exact ⟨by positivity, by nlinarith [Real.sq_sqrt (show 0 ≤ (m:ℝ) by positivity)]⟩
  push_cast at h t r y a ⊢
  linarith only [h,t,r,y,a]

theorem theta_gap (hm : 90000 ≤ m) : θ (540*m:ℕ) < θ (660*m:ℕ) := by
  have b : (300:ℝ)^2 ≤ m := by exact_mod_cast hm
  have q : (300:ℝ) ≤ √m := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (m:ℝ) by positivity), Real.sqrt_nonneg (m:ℝ)]
  have t : 904*√m < 7/2*(m:ℝ) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ (m:ℝ) by positivity)]
  have p : 0 < m := by omega
  apply lt_of_le_of_lt (upper_block p)
  refine lt_of_lt_of_le ?_ (lower_block p)
  linarith only [t,mul_le_mul_of_nonneg_right slope_gap (Nat.cast_nonneg (α := ℝ) m)]

#print axioms upper_block
#print axioms lower_block
#print axioms theta_gap
end Bounds766.Interval
