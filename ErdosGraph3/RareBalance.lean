import ErdosGraph3.RarePhase

/-!
# Solving the parameter inequalities

The transition cost is q = 8192d/log r. Squaring the required inequality
and substituting β² = q⁵ gives an inequality in X, q and d alone.
The small-order alternative uses the existing direct greedy theorem.
-/

noncomputable section
namespace Bounds567.Packing.Rare
open Finset SimpleGraph Real
open scoped Classical

variable {X r p q n D β : ℝ} {d t : ℕ}

lemma price_balance (xp : 0 < X) (lp : 1024 ≤ log r)
    (top : (2:ℝ)^163*(d:ℝ)^15 ≤ X^6*(log r)^11)
    (qp : 0 < q) (price : 8192*(d:ℝ) = q*log r) (bp : 0 < β) (sq : q^5 = β^2) :
    β ≤ X ∧ 1024*(d:ℝ)^2*β*q^3 ≤ X^3 := by
  have a : 0 < log r := by linarith
  have u : 1024^2*(d:ℝ)^4*q^11 ≤ X^6 := by
    apply le_of_mul_le_mul_right _ (pow_pos a 11)
    calc
      _ = 1024^2*(d:ℝ)^4*(q*log r)^11 := by ring
      _ = (2:ℝ)^163*(d:ℝ)^15 := by rw [← price]; ring
      _ ≤ _ := top
  have v : 1024*(d:ℝ)^2*β*q^3 ≤ X^3 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (pow_pos xp 3).le
    calc
      _ = 1024^2*(d:ℝ)^4*β^2*q^6 := by ring
      _ = 1024^2*(d:ℝ)^4*q^11 := by rw [← sq]; ring
      _ ≤ _ := by linarith only [u]
  have e : q ≤ 8*d := by
    linarith only [price,mul_le_mul_of_nonneg_left lp qp.le]
  have l : q^2 ≤ 1024*(d:ℝ)^2 := by
    linarith only [pow_le_pow_left₀ qp.le e 2,sq_nonneg (d:ℝ)]
  refine ⟨?_,v⟩
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) xp.le
  calc
    β^3 = q^2 * (β*q^3) := by rw [show q^2*(β*q^3) = β*q^5 by ring,sq]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ β*q^3)).trans
      (by linarith only [v])

#print axioms price_balance
end Bounds567.Packing.Rare
