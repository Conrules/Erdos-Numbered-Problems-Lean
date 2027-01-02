import ErdosGraph3.SplitMomentCaps

/-!
# Stopping the trace recursion with a uniform cap

The factor seven includes the total outside mass. The cubic
estimate at the terminal nodes uses no moment input.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

variable {S : Type} [Fintype S] {w : S → ℝ}
  {M L E δ θ : ℝ}

namespace Net

variable {N : Net S}

omit [Fintype S] in
theorem Cap.hs_le (p : Cap N L) (s : S) :
    hs (op (N.μ s) (N.ν s) (N.W s)) ≤ exp (4*L) := by
  have e : exp (4*L) = exp L * exp L * (exp L)^2 := by
    rw [sq,← exp_add,← exp_add]
    congr 1
    ring
  rw [e]
  calc
    _ ≤ ∑ i, ∑ j, N.μ s i * N.ν s j * (exp L)^2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      simp only [op,operator,Matrix.of_apply,half,mul_pow,sq_sqrt (N.left s i),
        sq_sqrt (N.right s j)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (N.pos s i j) (p.bound s i j) 2)
        (mul_nonneg (N.left s i) (N.right s j))
    _ ≤ _ := by
      simp only [← Finset.sum_mul,← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (p.first s) (p.second s)
        (sum_nonneg (fun j _ => N.right s j)) (exp_pos _).le) (sq_nonneg _)

omit [Fintype S] in
theorem Cap.cost_le (p : Cap N L) (s : S) : N.cost s ≤ exp (6*L) := by
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (exp_pos _).le
  refine (frobenius _).trans ((pow_le_pow_left₀ (hs_pos _) (p.hs_le s) 3).trans_eq ?_)
  rw [← exp_nat_mul,← exp_nat_mul]
  push_cast
  congr 1
  ring

theorem Cap.terminal (p : Cap N L) (u : ∀ s, 0 ≤ w s) (v : ∑ s, w s ≤ exp L) :
    N.total w ≤ exp (7*L) := by
  calc
    _ ≤ ∑ s, w s * exp (6*L) := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (p.cost_le s) (u s)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply le_trans (mul_le_mul_of_nonneg_right v (exp_pos _).le)
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)

end Net

#print axioms Net.Cap.hs_le
#print axioms Net.Cap.terminal
end Bounds562.Cubic
