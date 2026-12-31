import ErdosGraph3.BicliqueMatrixForce

/-!
# Dimension parameters

Set the number of rows to twice the integer part of n²/4.
Control the effect of rounding on the binomial comparison.
-/

noncomputable section
namespace Bounds560.Matrix
open Finset Real Bounds560.Rows
open scoped Classical

variable {V W : Type} {X H : Finset V} {Y T : Finset W} {A : V → W → Prop}
  {x y : V} {i j : W} {t u r z : ℝ} {a b m n k : ℕ}

def halfSide (n : ℕ) := n^2/4

def intercept (r : ℝ) := r^4 - r^2/2 + 8*r + 5

lemma half_bounds (n : ℕ) : 4 * (halfSide n:ℝ) ≤ (n:ℝ)^2 ∧
    (n:ℝ)^2 ≤ 4 * (halfSide n:ℝ) + 3 := by
  exact_mod_cast show 4*(n^2/4) ≤ n^2 ∧ n^2 ≤ 4*(n^2/4)+3 from by omega

lemma parameters (a : 4096 ≤ n) (m : b+2 = n) :
    b ≤ halfSide n ∧ (b:ℝ)*(b-1) ≤ 4*((halfSide n:ℝ)-b+1) ∧
      (n:ℝ)^2/2-3*n ≤ denom (halfSide n) b ∧ 0 < denom (halfSide n) b := by
  have w := (half_bounds n).2
  have e : (b:ℝ)+2 = n := by exact_mod_cast m
  have g : 4096 ≤ (n:ℝ) := by exact_mod_cast a
  have s : 4096*(n:ℝ) ≤ (n:ℝ)^2 := by
    linarith only [mul_le_mul_of_nonneg_right g (Nat.cast_nonneg n)]
  unfold denom
  refine ⟨(Nat.cast_le (α := ℝ)).mp ?_,?_,?_,?_⟩
  · linarith only [w,g,s,e]
  · rw [←e] at w
    linarith only [w,Nat.cast_nonneg (α := ℝ) b]
  · linarith only [e,w]
  linarith only [w,s,e,g]
#print axioms half_bounds
#print axioms parameters
end Bounds560.Matrix
