import ErdosGraph3.CubeSweepRate
import ErdosGraph3.CubeStateGraph

/-!
# The coefficient four for ordered supersaturation

In dimension n the ordered estimate at edge density 1/2 + ε
forces a fraction at least 4δ² of all coordinate squares when
0 ≤ δ ≤ ε - 10/sqrt(n) - 1/n. The scaled inequality is a
little stronger and has no division by n-1.

This treats the ordered rules of CubeOrdered, not unrestricted
subgraphs in https://www.erdosproblems.com/86.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph
variable {n : ℕ} {H : Graph n} {ε δ : ℝ}

namespace Sweep

theorem fraction {S r : ℝ} (z : (2 : ℝ)^n * (2*δ*n)^2 ≤ 8*r*S) :
    4*δ^2 * squareCount (cube n) ≤ r*S := by
  have a := mul_nonneg (sq_nonneg δ) (show 0 ≤ (2 : ℝ)^n*n by positivity)
  linarith only [z,a,congrArg (fun v => δ^2*v) (all_squares n)]

theorem ordered_count (hn : 0 < n) (h : H ≤ cube n) (s : OrderedRule H) (hd : 0 ≤ δ)
    (c : δ*n + 10*Real.sqrt n + 1 ≤ ε*n)
    (e : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    (2 : ℝ)^n * (2*δ*n)^2 ≤ 8*squareCount H := by
  have w : 2*δ*n + 20*Real.sqrt (univ : Finset (Fin n)).card + 2 ≤
      ∑ i, bias (edgeRule H) i := by
    rw [card_univ,Fintype.card_fin]
    linarith only [c,graph_bias hn h e]
  have a := quadratic s (edge_blind H) (by positivity : 0 ≤ 2*δ*n) w
  rw [← square_identity H,mul_left_comm]
  exact mul_le_mul_of_nonneg_left a (by positivity)

end Sweep

theorem erdos_86_ordered_squares (hn : 0 < n) (h : H ≤ cube n) (s : OrderedRule H)
    (hd : 0 ≤ δ) (c : δ*n + 10*Real.sqrt n + 1 ≤ ε*n)
    (e : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) :
    4*δ^2 * squareCount (cube n) ≤ (squareCount H : ℝ) := by
  have z := Sweep.ordered_count hn h s hd c e
  have w := Sweep.fraction (r := 1) (S := squareCount H) (n := n) (δ := δ) (by simpa using z)
  simpa using w

#print axioms Sweep.ordered_count
#print axioms erdos_86_ordered_squares
end Bounds86
