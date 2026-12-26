import ErdosGraph3.RadoPolynomial
import Mathlib.Tactic.LinearCombination

/-!
# Progress of the polynomial lower estimate

At every deletion, the order may exceed its lower estimate. Multiply
this surplus by 100 K^2 and call the result x. The next shortfall is
then large enough to pay for the increase in credit less x. An upper
bound for each smaller independence number controls the accumulated
fees.
-/

namespace Bounds112.Potential
variable {K p N n C b : ℤ}

def saved (K p N n : ℤ) := scale K * (n - N + p*(2*K-p+2))

theorem saved_zero (K N : ℤ) : saved K 0 N N = 0 := by
  unfold saved
  ring

theorem saved_step {n' : ℤ} (e : n' + 2*(K-p) + 1 = n + b) :
    saved K (p+1) N n' = saved K p N n + scale K * b := by
  unfold saved
  linear_combination (scale K) * e

theorem within_room (h : 20*N ≥ target K) (t : 20*n ≤ target (K-p)) :
    saved K p N n ≤ room K p := by
  rw [room_eq]
  have f := mul_le_mul_of_nonneg_left
    (show 20*n - 20*N ≤ target (K-p) - target K by omega)
    (show 0 ≤ 5*K^2 by positivity)
  unfold saved scale
  linarith only [f]

theorem reset_fee {C' n' : ℤ}
    (c : scale K * C ≤ fees K p + 2*(K-p+2) * saved K p N n)
    (r : saved K p N n ≤ room K p)
    (e : n' + 2*(K-p) + 1 = n + b)
    (c' : C' = C + 4*(K-p) + 2*(K-p+1)*b) :
    scale K * C' ≤ fees K (p+1) + 2*(K-(p+1)+2) * saved K (p+1) N n' := by
  rw [fees_step,saved_step e,c']
  linarith only [c,r]

theorem bound_floor (orig : 20*N ≥ target K) (lo : credit K p ≤ saved K p N n) :
    floorSize K p ≤ scale K * n := by
  have a := mul_le_mul_of_nonneg_left orig (show 0 ≤ 5*K^2 by positivity)
  unfold floorSize scale
  unfold saved scale at lo
  linarith only [lo,a]

theorem order_lower (hK : 200 ≤ K) (hp : 0 ≤ p) (hk : 2*p ≤ K)
    (orig : 20*N ≥ target K) (lo : credit K p ≤ saved K p N n) :
    2*(K-p+2) ≤ n := by
  have h : 0 < K := by omega
  have sc : 0 < scale K := by unfold scale; positivity
  have lower := bound_floor orig lo
  exact le_of_mul_le_mul_left ((size_lower hK hp hk).trans lower) sc

theorem pay (hK : 200 ≤ K) (hp : 0 ≤ p) (hk : 2*p ≤ K)
    (orig : 20*N ≥ target K)
    (c : scale K * C ≤ fees K p + 2*(K-p+2) * saved K p N n)
    (lo : credit K p ≤ saved K p N n)
    (cost : 2*p*n ≤ b*n + C) :
    credit K (p+1) ≤ saved K p N n + scale K * b := by
  have h : 0 < K := by omega
  have sc : 0 < scale K := by unfold scale; positivity
  have lower := bound_floor orig lo
  have size := order_lower hK hp hk orig lo
  have nz : 0 < n := by omega
  have t : fees K p + 2*(K-p+2)*credit K p ≤ rate K p * n := by
    apply le_of_mul_le_mul_left _ sc
    exact (budget_poly hp hk).trans
      ((mul_le_mul_of_nonneg_left lower (rate_pos hp hk)).trans_eq
        (by ac_rfl))
  have spare := mul_le_mul_of_nonneg_right size (sub_nonneg.mpr lo)
  have f : scale K * C ≤ rate K p * n + (saved K p N n - credit K p) * n := by
    linarith only [spare,t,c]
  have g := mul_le_mul_of_nonneg_left cost sc.le
  unfold rate at f
  apply le_of_mul_le_mul_right _ nz
  linarith only [f,g]

#print axioms pay
end Bounds112.Potential
