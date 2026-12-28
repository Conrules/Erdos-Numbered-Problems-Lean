import ErdosGraph3.CubeDefect

/-!
# Edge excess, approximation error and squares on a fixed set of axes

Condition on the exterior bits. On a face without defects the
upper bound for the reference class applies directly. Charge every
other face at the full rate, then integrate over the exterior bits.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

variable {V : Type*} [LinearOrder V] [Fintype V] {J : Finset V} {f g : Rules V}
  {N d : ℕ}

theorem face_score (pn : 0 < N) (h : Fits d J g) (l : N * limit d N ≤ J.card)
    (f : Rules V) (x : Finset V) :
    (N : ℝ) * (∑ i ∈ J, bias (pin J f x) i) ≤
      8 * J.card + (N : ℝ) * J.card * ind (somewhere J (defect J f g) x) := by
  by_cases t : somewhere J (defect J f g) x
  · rw [ind,if_pos t,mul_one]
    have b := sum_le_sum (s := J) (fun i _ => bias_le (pin J f x) i)
    rw [sum_const,nsmul_eq_mul,mul_one] at b
    exact (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg N)).trans
      (le_add_of_nonneg_left (by positivity))
  · rw [ind,if_neg t,mul_zero,add_zero]
    obtain ⟨e,q⟩ := no_defect t
    have w (i : V) (hi : i ∈ J) : bias (pin J f x) i = bias (pin J g x) i := by
      unfold bias
      rw [e i hi]
    rw [sum_congr rfl w]
    exact good_face_bound pn l h x (square_copy q e)

theorem face_stability (pn : 0 < N) (h : Fits d J g) (l : N * limit d N ≤ J.card)
    (f : Rules V) :
    (N : ℝ) * (∑ i ∈ J, bias f i) ≤ 8 * J.card +
      (N : ℝ) * J.card * 2^J.card *
        ((∑ i ∈ J, err f g i) + ∑ i ∈ J, ∑ j ∈ J, sqRate f i j) := by
  have t := (uniform V).mono (face_score pn h l f)
  rw [(uniform V).left,pin_total,(uniform V).add,(uniform V).const,
    (uniform V).left] at t
  have b := (face_union J (defect J f g)).trans
    (mul_le_mul_of_nonneg_left (defect_total J f g) (by positivity))
  refine t.trans (add_le_add le_rfl ?_)
  rw [mul_assoc ((N : ℝ) * J.card)]
  exact mul_le_mul_of_nonneg_left b (by positivity)

#print axioms face_stability
end Bounds86
