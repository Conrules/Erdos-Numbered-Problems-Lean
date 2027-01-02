import ErdosGraph3.SplitCubicSaving

/-!
# An integrated inequality for three kernels

The scaling parameter on each edge may be different. Only
the product of the three scales enters the final bound. This
allows both two and three switched edges.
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

variable {A : S → X → Y → ℝ} {B : S → Y → Z → ℝ} {C : S → Z → X → ℝ}
  {a b c n : ℝ}

def triangles (w : S → ℝ) (μ : S → X → ℝ) (ν : S → Y → ℝ) (τ : S → Z → ℝ)
    (A : S → X → Y → ℝ) (B : S → Y → Z → ℝ) (C : S → Z → X → ℝ) :=
  ∑ s, w s * |cycle (μ s) (ν s) (τ s) (A s) (B s) (C s)|

theorem amgm {x : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) (r : 0 ≤ c)
    (h : x^3 ≤ a*b*c) : 3*x ≤ a+b+c := by
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (add_nonneg (add_nonneg p q) r)
  linarith only [h,mul_nonneg (sq_nonneg (a-b)) r,
    mul_nonneg (sq_nonneg (a+b-2*c)) (show 0 ≤ 4*(a+b)+c by positivity)]

theorem integrated (pw : ∀ s, 0 ≤ w s) (px : ∀ s i, 0 ≤ μ s i)
    (py : ∀ s j, 0 ≤ ν s j) (pz : ∀ s k, 0 ≤ τ s k)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ c) (ns : n^3 = a*b*c)
    (ha : a * cm w μ ν A ≤ K) (hb : b * cm w ν τ B ≤ K) (hc : c * cm w τ μ C ≤ K) :
    n * triangles w μ ν τ A B C ≤ K := by
  have g : 3*(n * triangles w μ ν τ A B C) ≤
      a * cm w μ ν A + b * cm w ν τ B + c * cm w τ μ C := by
    simp only [triangles,cm,Finset.mul_sum,← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    have t := measured_triangle (px s) (py s) (pz s) (A s) (B s) (C s)
    have j := amgm (mul_nonneg pa (T_pos (op (μ s) (ν s) (A s))))
      (mul_nonneg pb (T_pos (op (ν s) (τ s) (B s))))
      (mul_nonneg pc (T_pos (op (τ s) (μ s) (C s))))
      (x := n * |cycle (μ s) (ν s) (τ s) (A s) (B s) (C s)|) (by
        rw [mul_pow,ns]
        exact (mul_le_mul_of_nonneg_left t (mul_nonneg (mul_nonneg pa pb) pc)).trans_eq
          (by unfold cubic; ring))
    unfold cubic
    linarith only [mul_le_mul_of_nonneg_left j (pw s)]
  linarith only [g,ha,hb,hc]

#print axioms amgm
#print axioms integrated
end Bounds562.Cubic
