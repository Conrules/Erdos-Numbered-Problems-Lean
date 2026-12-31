import ErdosGraph3.BalancedSecondGraph

/-!
# The second coefficient as an eventual inequality

For fixed r one can take any coefficient strictly larger
than (r−1)/4. This version absorbs the explicit remainder
without needing to bound the threshold in terms of r.
-/

noncomputable section
namespace Bounds714.Second
open Finset Filter Bounds1158.Matrix
open scoped Classical

variable {α β : Type} {P : α → Finset β} {R : Finset α} {C : Finset β}
  {i : α} {j : β} {m n r s t k : ℕ} {x y z a b c d u v w D M A B L : ℝ}

open Bounds1158

lemma ratio_of_powers (p : 3 ≤ r) (n : ℕ) :
    scale n r 1 * (n:ℝ)^((2:ℝ)-3/r) = (n:ℝ)^((2:ℝ)-2/r) := by
  have q : 0 < r := by omega
  have y : 0 ≤ scale n r 1 := by unfold scale; positivity
  have a := exponent p q y (root n q)
  have b := exponent (show 2 ≤ r by omega) q y (root n q)
  rw [Nat.cast_ofNat] at a b
  rw [← a,← b,
    mul_left_comm,← pow_succ',show r-3+1 = r-2 by omega]

theorem asymptotic_graph (p : 3 ≤ r) (h : ((r:ℝ)-1)/4 < c) :
    ∀ᶠ n : ℕ in atTop, (exPair n r:ℝ) ≤
      (n:ℝ)^((2:ℝ)-1/r)/2 + c*(n:ℝ)^((2:ℝ)-2/r) := by
  have g : Tendsto (fun n : ℕ => scale n r 1) atTop atTop := by
    simp only [scale_one]
    exact (tendsto_rpow_atTop (show (0:ℝ) < (r:ℝ)⁻¹ by
      have : 0 < r := by omega
      positivity)).comp tendsto_natCast_atTop_atTop
  have e : 0 < 2*c-((r:ℝ)-1)/2 := by linarith
  filter_upwards [g.eventually (eventually_ge_atTop (4*(r:ℝ)^2)),
    (g.const_mul_atTop e).eventually (eventually_ge_atTop (constant r))] with n i j
  have b := mul_le_mul_of_nonneg_right j (by positivity : 0 ≤ (n:ℝ)^((2:ℝ)-3/r))
  change constant r * _ ≤ (2*c-((r:ℝ)-1)/2)*scale n r 1*_ at b
  rw [mul_assoc,ratio_of_powers p] at b
  linarith only [graph p i,b]

#print axioms ratio_of_powers
#print axioms asymptotic_graph
end Bounds714.Second
