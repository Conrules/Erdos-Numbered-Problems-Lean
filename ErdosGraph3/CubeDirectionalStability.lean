import ErdosGraph3.CubeDirectionalEnergy

/-!
# Stability toward uniform directional biases

At the ideal count, every direction has the same bias.
The error per direction is quadratic for a positive bias
and continues linearly into the negative half-line.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

namespace Directional

open Bounds86.Chroma Bounds86.Shape Bounds86.Dense

variable {n r : ℕ} {i j : Fin n} {g : Rules (Fin n)} {H : Graph n}
  {w : Fin n → ℝ}

def loss (g : Rules (Fin n)) (i : Fin n) :=
  (Real.sqrt n * up g i - 1)^2 + 2 * Real.sqrt n * (up g i - bias g i)

theorem loss_nn (g : Rules (Fin n)) (i : Fin n) : 0 ≤ loss g i :=
  add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr (le_max_left _ _)))

theorem loss_eq (g : Rules (Fin n)) (i : Fin n) :
    loss g i = (n:ℝ) * up g i ^ 2 - 2 * Real.sqrt n * bias g i + 1 := by
  unfold loss
  linarith only [congrArg (fun a => a * up g i ^ 2)
    (Real.sq_sqrt (Nat.cast_nonneg n))]

theorem total_loss (g : Rules (Fin n)) :
    ∑ i, loss g i = n * energy g - 2 * Real.sqrt n * (∑ i, bias g i) + n := by
  simp only [loss_eq,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,energy]

theorem stability (b : Blind univ g) :
    ∑ i, loss g i ≤ 2 * Real.sqrt n * (Real.sqrt n - ∑ i, bias g i) +
      n * pairs (faces g) univ := by
  rw [total_loss]
  linarith only [mul_le_mul_of_nonneg_left (excess b) (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    Real.sq_sqrt (Nat.cast_nonneg n)]

theorem optimal (a : mono H = 0)
    (e : (2:ℝ)^n*(n+Real.sqrt n) ≤ 4*(H.edgeSet.ncard:ℝ)) (h : H ≤ cube n)
    (i : Fin n) : Real.sqrt n * bias (edgeRule H) i = 1 := by
  have s : Real.sqrt n ≤ ∑ i, bias (edgeRule H) i := by
    rw [← edge_identity h] at e
    linarith only [(mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < 2^n)).mp e]
  have u : loss (edgeRule H) i ≤ 0 := by
    refine (single_le_sum (f := loss (edgeRule H)) (fun k _ => loss_nn _ k)
      (mem_univ i)).trans ?_
    rw [total_loss]
    linarith only [mul_le_mul_of_nonneg_left (budget a) (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      mul_le_mul_of_nonneg_left s (Real.sqrt_nonneg n),Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [loss] at u
  have t : 0 ≤ 2 * Real.sqrt n * (up (edgeRule H) i - bias (edgeRule H) i) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (le_max_left _ _))
  have v := sub_eq_zero.mp (eq_zero_of_pow_eq_zero
    (le_antisymm (by linarith only [u,t] : (Real.sqrt n * up (edgeRule H) i - 1)^2 ≤ 0)
      (sq_nonneg _)))
  linarith only [u,t,v,sq_nonneg (Real.sqrt n * up (edgeRule H) i - 1)]

end Directional

#print axioms Directional.loss_nn
#print axioms Directional.total_loss
#print axioms Directional.stability
#print axioms Directional.optimal
end Bounds86
