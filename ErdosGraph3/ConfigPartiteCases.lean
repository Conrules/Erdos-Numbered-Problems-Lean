import ErdosGraph3.ConfigPartiteLeading
import ErdosGraph3.BalancedCubicLower

/-!
# Four edges on four points and nine on six

Give all-order lower bounds and retain four terms at
twice the orders of the projective norm construction.
-/

noncomputable section
namespace Bounds1157.Partite
open Finset Filter Bounds1158 Bounds1157.Volume
open scoped Classical

variable {V : Type} {H B S F E G : Finset (Finset V)} {e f : Finset V} {x y : V}
  {a b c d h k m n q r s t u v : ℕ} {ε δ C : ℝ}
  {U : Finset V} {χ : V → Fin r} {L : Fin r → Finset V} {g : Fin r → ℕ}

open Bounds714 Bounds714.Norm Bounds714.Cubic

theorem four_by_four (u : C < (1/2:ℝ)^((3:ℝ)/2)) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^((3:ℝ)/2) ≤ (ex n 2 4 4:ℝ) := by
  have e : (2:ℝ)-1/↑(2:ℕ) = 3/2 := by norm_num
  rw [← e] at u ⊢
  exact leading (by decide) two_sharp u

theorem six_by_nine (u : C < (1/2:ℝ)^((5:ℝ)/3)) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^((5:ℝ)/3) ≤ (ex n 2 6 9:ℝ) := by
  have e : (2:ℝ)-1/↑(3:ℕ) = 5/3 := by norm_num
  rw [← e] at u ⊢
  exact leading (by decide) three_sharp u

theorem projective (h : IsPrimePow q) :
    lower_value (full_order q) (1/3) (28/81) ≤ (ex (2*full_order q) 2 6 9:ℝ) := by
  refine (lower_projective h).trans ?_
  have t := graph_cover (by decide : 0 < 3) (2*full_order q)
  rw [Nat.mul_div_cancel_left _ (by decide)] at t
  exact_mod_cast t

#print axioms four_by_four
#print axioms six_by_nine
#print axioms projective
end Bounds1157.Partite
