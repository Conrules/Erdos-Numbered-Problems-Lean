import ErdosGraph3.SplitMomentEmbedding

/-!
# Explicit local precision sufficient for each path

The middle error only pays for triple caps. Sharp errors pay
for both kinds of caps. After dropping the triples the pair
test alone supplies the required upper bound.
-/

noncomputable section
namespace Bounds562.Cubic
open Finset Real
open scoped Classical

open Bounds562.Star Bounds562.Star.Delete Split

variable {S : Type} [Fintype S] {w : S → ℝ}
  {M L D E δ θ η p ε : ℝ} {N : Net S}

def midCost (k : ℕ) (D η : ℝ) := k * exp (k*D) * η

def fineCost (n k : ℕ) (L D η ε : ℝ) :=
  exp (n*L+k*D) * (n+k+k*n*η) * ε

def graphCost (n : ℕ) (L ε : ℝ) := n * (exp (n*L)*ε)

theorem precise_errors {n k : ℕ} (hp : 1 ≤ p)
    (u : p^(n+k) ≤ exp δ) (a : midCost k D η ≤ θ/40)
    (b : fineCost n k L D η ε ≤ θ/40) :
    fullBudget n k L D p η ε ≤ exp (δ+θ/20) := by
  rw [exp_add]
  have j : 1+midCost k D η+fineCost n k L D η ε ≤ exp (θ/20) := by
    linarith only [a,b,Real.add_one_le_exp (θ/20)]
  calc
    _ = p^(n+k) * (1+midCost k D η+fineCost n k L D η ε) := by
      unfold fullBudget Delete.middle Delete.sharp midCost fineCost
      ring
    _ ≤ p^(n+k) * exp (θ/20) := mul_le_mul_of_nonneg_left j (pow_nonneg (zero_le_one.trans hp) _)
    _ ≤ _ := mul_le_mul_of_nonneg_right u (exp_pos _).le

theorem coarse_errors {n k : ℕ} (hp : 1 ≤ p)
    (u : p^n ≤ exp δ) (a : graphCost n L ε ≤ θ/40) (v : k*D ≤ E) :
    plainBudget n k L D p ε ≤ exp (δ+E+θ/40) := by
  have j : 1+graphCost n L ε ≤ exp (θ/40) := by
    linarith only [a,Real.add_one_le_exp (θ/40)]
  rw [exp_add,exp_add]
  calc
    _ = exp (k*D) * p^n * (1 + graphCost n L ε) := by
      unfold plainBudget Delete.budget graphCost
      ring
    _ ≤ exp E * exp δ * exp (θ/40) := by
      have s := pow_nonneg (zero_le_one.trans hp) n
      exact (mul_le_mul_of_nonneg_left j (mul_nonneg (exp_pos _).le s)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul (exp_le_exp.mpr v) u s (exp_pos _).le) (exp_pos _).le)
    _ = _ := by ring

#print axioms precise_errors
#print axioms coarse_errors
end Bounds562.Cubic
