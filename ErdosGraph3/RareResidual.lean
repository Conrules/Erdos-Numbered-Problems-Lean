import ErdosGraph3.RareCapacity

/-!
# Positive-fraction packing after removing conflicts

The exponential and pointwise parameters follow from the price equation.
The score here is the original pair-overlap score for a large fraction of
the available sites.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

namespace Phase
variable {X r q β n D L : ℝ} {d t : ℕ} (h : Phase X r q β d)
include h

theorem capacity (b : X ≤ 4*q*n) (un : n ≤ X) (np : 0 < n)
    (sz : 768*(t:ℝ) ≤ n) : Capacity n (6*√q) 2 r (48*log X) ((d:ℝ)*r^64) d t := by
  obtain ⟨room,price⟩ := h.star b
  obtain ⟨l,step,w,risk,shared⟩ := h.space room
  have rp := h.rp
  have qp := h.qp
  have large : 4 ≤ X := by linarith only [h.upper_order,one_le_pow₀ h.one (n := 120)]
  have a : 1 ≤ 48*log X := by linarith only [h.log_bound]
  have g : 1 ≤ √q := Real.one_le_sqrt.mpr (le_trans (one_le_pow₀ h.one) h.qlo)
  have cap : exp (8*(6*√q)/n*(d:ℝ)) ≤ r := by
    rw [← Real.le_log_iff_exp_le rp,div_mul_eq_mul_div,div_le_iff₀ np]
    linarith only [mul_le_mul_of_nonneg_right price h.lp.le,
      congrArg (fun u => u*√q) h.price,mul_pos np h.lp]
  have tests : budget n t ≤ exp (48*log X/16) := by
    have tx : (t:ℝ) ≤ X := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have u : n+2+(t:ℝ) ≤ X^2 := by nlinarith
    rw [show 48*log X/16 = log (X^3) by rw [Real.log_pow]; norm_num; ring,
      Real.exp_log (pow_pos h.xp 3)]
    exact (mul_le_mul tx u (by positivity) h.xp.le).trans_eq (by ring)
  refine ⟨?_,by linarith only [g],step,w,risk,sz,shared,tests⟩
  refine ⟨h.one,a,?_,by simpa using l,cap,by linarith only [risk,np],?_⟩
  · have ap : 0 < 48*log X := by linarith
    linarith only [step,mul_le_mul_of_nonneg_left
      (show r ≤ r^2 from le_self_pow₀ h.one (by decide)) (by positivity : 0 ≤ 48*log X*√q)]
  · have e : 1*(n+1) ≤ X^3 := by
      have u : X^2 ≤ X^3 := pow_le_pow_right₀ (by linarith) (by decide)
      nlinarith
    rw [Nat.cast_one]
    refine e.trans ?_
    rw [← Real.log_le_iff_le_exp (pow_pos h.xp 3),Real.log_pow]
    norm_num
    linarith

end Phase

#print axioms Phase.capacity
end Bounds567.Packing.Rare
