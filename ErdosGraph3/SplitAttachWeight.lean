import ErdosGraph3.SplitAttachMasks

/-!
# Testing an arbitrary bounded weight at full precision

A test for indicator functions supported on the target gives the
same inequality for arbitrary nonnegative weights with the error
scaled by the weight cap. Only the positive excess is tested.
-/

noncomputable section
namespace Bounds562.Star.Attach
open Finset SimpleGraph Real
open scoped Classical

open Split Copies

variable {X V J Y : Type} [Fintype X] [Fintype V] [Fintype J] [Fintype Y]
  {μ : Law V} {σ : Law X} {a b c d e M H R L η ε δ : ℝ} {n k : ℕ}
  {F : X → V → ℝ} {P : X → Prop} {B : J → X → V → Prop}

variable {Q : X → Prop}

variable {W f : X → ℝ} {A : ℝ}

theorem Against.weight (t : Against σ P f c e) (pos : 0 ≤ A)
    (cap : ∀ x, 0 ≤ W x ∧ W x ≤ A) :
    avg σ (fun x => W x * f x) P ≤ c * avg σ W P + A*e := by
  let Q x := P x ∧ c < f x
  have y := t Q (fun _ h => h.1)
  have m : avg σ (fun x => W x * f x) P - c * avg σ W P ≤
      A * (avg σ f Q - c * pr σ Q) := by
    rw [pr,avg,avg,avg,avg,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib,mul_sum]
    refine sum_le_sum ?_
    intro x _
    by_cases h : P x
    · rw [if_pos h,if_pos h]
      by_cases u : c < f x
      · have d : Q x := ⟨h,u⟩
        rw [if_pos d,if_pos d]
        have b := mul_le_mul_of_nonneg_right (cap x).2
          (mul_nonneg (σ.pos x) (sub_nonneg.mpr u.le))
        linarith only [b]
      have d : ¬ Q x := fun g => u g.2
      rw [if_neg d,if_neg d,mul_zero,sub_zero,mul_zero]
      have b := mul_le_mul_of_nonneg_left (le_of_not_gt u)
        (mul_nonneg (σ.pos x) (cap x).1)
      linarith only [b]
    · simp [h,Q]
  linarith only [m,mul_le_mul_of_nonneg_left y pos]

theorem lower_weight (h : pr σ (fun x => P x ∧ f x < c) ≤ ε)
    (u : c ≤ 1) (fn : ∀ x, 0 ≤ f x)
    (pos : 0 ≤ A) (cap : ∀ x, 0 ≤ W x ∧ W x ≤ A) :
    c * avg σ W P ≤ avg σ (fun x => W x * f x) P + A * ε := by
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left h pos))
  rw [pr,avg,avg,avg,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum ?_
  intro x _
  have sp := σ.pos x
  by_cases hx : P x
  · rw [if_pos hx,if_pos hx]
    have w := mul_nonneg sp (cap x).1
    by_cases j : f x < c
    · rw [if_pos (show P x ∧ f x < c from ⟨hx,j⟩)]
      have b := mul_le_mul_of_nonneg_left (cap x).2 sp
      have r := mul_nonneg w (fn x)
      linarith only [b,r,mul_le_mul_of_nonneg_right u w]
    rw [if_neg (show ¬ (P x ∧ f x < c) from fun t => j t.2)]
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt j) w]
  · simp [hx]

#print axioms Against.weight
#print axioms lower_weight
end Bounds562.Star.Attach
