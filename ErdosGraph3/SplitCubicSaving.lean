import ErdosGraph3.SplitCubicExternal

/-!
# Integrated gains with and without fixed column Gram matrices

The weaker invariance may hold only after integration over
the outside positions. The stronger one is required at each
outside tuple and gives the larger saving.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Matrix
open scoped MatrixOrder

variable {X Y Z S : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype S]

variable {I : Type} [Fintype I] [DecidableEq I]
  {w : S → ℝ} {μ : S → X → ℝ} {ν : S → Y → ℝ} {τ : S → Z → ℝ}
  {D : Finset (Finset I)} {J : Finset I} {K : ℝ}

namespace Switch

variable {A : Switch S X Y I}

theorem saving (u : ∀ s, 0 ≤ w s) (h : A.Bound w μ ν K) (g : A.Flat w μ ν D J) :
    D.card * cm w μ ν (A.mask J) ≤ K := by
  calc
    _ = ∑ _d ∈ D, cm w μ ν (A.mask J) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ d ∈ D, cm w μ ν (A.mask d) := sum_le_sum g
    _ ≤ _ := by
      unfold cm
      rw [sum_comm]
      apply le_trans _ (A.average_bound h)
      apply sum_le_sum
      intro s _
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (subset_bound (μ s) (ν s) (A.U s) (A.V s) D) (u s)

theorem strong (u : ∀ s, 0 ≤ w s) (h : A.Bound w μ ν K) (g : A.Fixed μ ν D J) :
    (√(D.card : ℝ))^3 * cm w μ ν (A.mask J) ≤ K := by
  rw [cm,Finset.mul_sum]
  apply le_trans _ (A.average_bound h)
  apply sum_le_sum
  intro s _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (common_gram (U := A.U s) (V := A.V s)
    (μ := μ s) (ν := ν s) (J := J) (D := D) (g s)) (u s)

end Switch

theorem cm_swap (w : S → ℝ) (μ : S → X → ℝ) (ν : S → Y → ℝ) (A : S → X → Y → ℝ) :
    cm w ν μ (fun s => Function.swap (A s)) = cm w μ ν A := by
  apply sum_congr rfl
  intro s _
  simp only [cubic,op,← trans,T_transpose]

#print axioms Switch.saving
#print axioms Switch.strong
#print axioms cm_swap
end Bounds562.Cubic
