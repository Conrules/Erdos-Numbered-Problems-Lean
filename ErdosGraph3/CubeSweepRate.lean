import ErdosGraph3.CubeSweepToll

/-!
# A quadratic supersaturation inequality for ordered rules

Let b be total bias and Q the total square count divided by the
number of words. For every t > 0 the inequality is
t (b - 20 sqrt(n)) ≤ 2Q + (t + 1/2)².
In particular any excess u ≥ 0 of b over 20 sqrt(n) + 2 forces
u² ≤ 8Q. No square-freeness hypothesis is used.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Sweep

variable {V : Type*} [LinearOrder V] {I B C x : Finset V}
  {f : Rules V} {i j a b : V}

variable {p q : Finset V → ℝ}

variable [Fintype V]

variable {t : ℝ}

theorem total_bias (h : SideSymmetric I f) (b : Blind I f) (ht : 0 < t) :
    (∑ i ∈ I, bias f i) ≤
      2 * (∑ i ∈ I, charge I f i (avg (ramp I f t) (pre I i))) + 20*Real.sqrt I.card := by
  let W := ramp I f t
  have r : Rising W := ramp_rising I f ht
  have e (i : V) (hi : i ∈ I) :
      bias f i ≤ 2*charge I f i (avg W (pre I i)) +
      8*step W (pre I i) i + 6*rootLoss (width I i) :=
    direction b hi ((r.unit _).project _) (avg_later h hi t)
      (orbit_fixed (insert i (pre I i)) (W (pre I i)))
  have z := sum_le_sum e
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at z
  refine z.trans ?_
  change 2 * (∑ i ∈ I, charge I f i (avg W (pre I i))) +
    8 * (∑ i ∈ I, step W (pre I i) i) + 6 * (∑ i ∈ I, rootLoss (width I i)) ≤
    2 * (∑ i ∈ I, charge I f i (avg W (pre I i))) + _
  linarith only [r.total I,width_sum I]

theorem tangent (h : SideSymmetric I f) (b : Blind I f) (ht : 0 < t) :
    t * ((∑ i ∈ I, bias f i) - 20*Real.sqrt I.card) ≤
      2*pairs (sqRate f) I + (t+1/2)^2 := by
  linarith only [mul_le_mul_of_nonneg_left (total_bias h b ht) ht.le,charges h ht]

theorem dual {b c r Q u : ℝ} (hu : 0 ≤ u) (hr : 0 < r)
    (v : ∀ t : ℝ, 0 < t → t * (b - c) ≤ 2*Q + r*(t+1/2)^2)
    (l : u + c + 2*r ≤ b) : u^2 ≤ 8*r*Q := by
  let a := (u+r)/(2*r)
  have ha : 0 < a := by dsimp [a]; positivity
  have e : a*(2*r) = u+r := div_mul_cancel₀ _ (by positivity)
  have d := v a ha
  have z : (u+r)^2 ≤ 8*r*Q + r^2 := by
    have m := mul_le_mul_of_nonneg_left l ha.le
    have t : (u+r)^2 = (2*r*a)^2 := by rw [mul_comm (2*r),e]
    rw [t]
    linarith only [mul_le_mul_of_nonneg_left d hr.le,mul_le_mul_of_nonneg_left m hr.le,
      congrArg (fun y => a*r*y) e]
  linarith only [z,mul_nonneg hu hr.le]

theorem quadratic (h : SideSymmetric I f) (b : Blind I f) {u : ℝ} (hu : 0 ≤ u)
    (l : u + 20*Real.sqrt I.card + 2 ≤ ∑ i ∈ I, bias f i) :
    u^2 ≤ 8*pairs (sqRate f) I := by
  have w := dual (c := 20*Real.sqrt I.card) (b := ∑ i ∈ I, bias f i)
    (Q := pairs (sqRate f) I) hu (by norm_num : (0:ℝ) < 1)
    (fun t ht => by rw [one_mul]; exact tangent h b ht) (by simpa using l)
  simpa using w

end Sweep

#print axioms Sweep.total_bias
#print axioms Sweep.tangent
#print axioms Sweep.dual
#print axioms Sweep.quadratic
end Bounds86
