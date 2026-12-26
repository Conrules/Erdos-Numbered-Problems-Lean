import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positions of the independent side in the coupled cut

The target order P has leading coefficient 3/4. The simultaneous
bound on the degree deficit uses slope W. The function E measures
the allowance above the maximum possible number of vertices with
one neighbour. We need four ranges according to k/r, where r is
the shortfall of the independent side. All constants are exact.
-/

noncomputable section
namespace Bounds112.Quarter

def P (r : ℝ) : ℝ := 0.75*r^2 + 3.5*r
def W (r : ℝ) : ℝ := 2.5*r + 10
def E (k r : ℝ) : ℝ := 2.05*r^2 - 0.58*k*r + 0.0415*k^2 + 9.5*r + 5

def cost (k r : ℝ) : ℝ :=
  2*k + 2*(k+1)*r + 0.05*r^2 - 0.58*k*r + 0.0415*k^2 + 5.5*r + 5

theorem cost_eq (k r : ℝ) : cost k r = 2*(k-r)*(r+1) + E k r := by
  unfold cost E
  ring

variable {k r : ℝ}

theorem E_floor (hr : 0 ≤ r) (hk : 0 ≤ k) : 10*r ≤ E k r ∧ 4*(r+1) ≤ E k r := by
  have a : 10*r + 0.016*(r-16)^2 + 0.9 ≤ E k r := by
    unfold E
    linarith only [sq_nonneg (k-7*r),mul_nonneg hk hr,sq_nonneg r,hr]
  constructor
  · linarith only [a,sq_nonneg (r-16)]
  · linarith only [a,sq_nonneg r,hr]

theorem E_near (hr : 0 ≤ r) (lo : 3.5*r ≤ k) :
    (4*r-k)*r + 10*r ≤ E k r := by
  have a : 0 ≤ k - 3.5*r := by linarith
  unfold E
  linarith only [sq_nonneg (k-3.5*r),mul_nonneg a hr,
    sq_nonneg (r-10),sq_nonneg r]

theorem E_middle (lo : 1.75*r ≤ k) (hi : k ≤ 3.5*r) :
    W r * P r + 4*(k-r)*(r+1) ≤ (k + 0.25*r + 5)*E k r := by
  have a : 0 ≤ k-1.75*r := by linarith
  have b : 0 ≤ 3.5*r-k := by linarith
  have u := sq_nonneg (k-1.75*r)
  have v := sq_nonneg (3.5*r-k)
  unfold W P E
  linarith only [a,b,u,v,mul_nonneg a b,mul_nonneg a u,mul_nonneg b u,
    mul_nonneg a v,mul_nonneg b v]

theorem E_high (hr : 0 ≤ r) (lo : r ≤ k) (hi : k ≤ 1.75*r) :
    (3*r-k+5)*P r + 2*(k-r)*(r+1) ≤ (r+2)*E k r := by
  have a : 0 ≤ k-r := by linarith
  have b := sq_nonneg (k-r)
  have u := sq_nonneg r
  unfold E P
  linarith only [hr,hi,b,u,mul_nonneg a hr,mul_nonneg hr b,mul_nonneg a u,mul_nonneg hr u]

theorem E_full (hr : 0 ≤ r) : 2*P r ≤ E r r := by
  unfold E P
  linarith only [hr,sq_nonneg r]

#print axioms E_middle
end Bounds112.Quarter
