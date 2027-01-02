import ErdosGraph3.SplitRoleEvents

/-!
# An upper tail bound with exceptional lower scores

It suffices to bound the mean of a clipped score and agree with the
true score away from a small set. This formulation keeps the actual
total mass. It permits the pointwise lower comparison to fail on the
exceptional set.
-/

noncomputable section
namespace Bounds562.Role
open Finset SimpleGraph Real
open scoped Classical

variable {X : Type*} [Fintype X] {μ : X → ℝ} {A B : X → Prop}

variable {f : X → ℝ} {K H D σ L : ℝ}

theorem tail (pn : ∀ x, 0 ≤ μ x) (kd : 0 ≤ K) (dp : 0 < D)
    (low : ∀ x, -K ≤ f x - L) (good : ∀ x, ¬B x → L ≤ f x)
    (mean : ∑ x, μ x * (f x - L) ≤ H) (bad : event μ B ≤ σ) :
    event μ (fun x => L + D < f x) ≤ (H + K * σ)/D := by
  have h (x : X) :
      (if L + D < f x then μ x else 0) * D ≤
      μ x * (f x - L) + K * (if B x then μ x else 0) := by
    by_cases b : B x
    · rw [if_pos b]
      split
      · next w =>
          refine (mul_le_mul_of_nonneg_left (show D ≤ f x - L by linarith) (pn x)).trans ?_
          exact le_add_of_nonneg_right (mul_nonneg kd (pn x))
      · rw [zero_mul]
        nlinarith [mul_le_mul_of_nonneg_left (low x) (pn x)]
    rw [if_neg b,mul_zero,add_zero]
    split
    · next w => exact mul_le_mul_of_nonneg_left (by linarith) (pn x)
    · rw [zero_mul]
      exact mul_nonneg (pn x) (sub_nonneg.mpr (good x b))
  rw [le_div_iff₀ dp,event,sum_mul]
  refine (sum_le_sum (fun x _ => h x)).trans ?_
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add mean (mul_le_mul_of_nonneg_left bad kd)

theorem clip (pn : ∀ x, 0 ≤ μ x) (kd : 0 ≤ K) (dp : 0 < D)
    (low : ∀ x, -K ≤ f x - L) (good : ∀ x, ¬B x → L ≤ f x)
    (mean : ∑ x, μ x * (f x - L) ≤ H) (bad : event μ B ≤ σ)
    (agree : ∀ x, ¬B x → f x ≤ L + D → A x) :
    event μ (fun x => ¬A x) ≤ σ + (H + K * σ)/D := by
  apply le_trans _ ((event_or pn B (fun x => L+D < f x)).trans
    (add_le_add bad (tail pn kd dp low good mean bad)))
  exact event_mono pn (fun x hx => or_iff_not_imp_left.mpr
    fun b => lt_of_not_ge fun n => hx (agree x b n))

#print axioms tail
#print axioms clip
end Bounds562.Role
