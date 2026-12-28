import ErdosGraph3.CubeCutSum
import ErdosGraph3.CubeGraph

/-!
# An explicit finite-dimensional bound for ordered rules

The rule in direction i can use two arbitrary counts, the number
of ones before i and the number after it, in any way depending on
i. Only invariance under the corresponding swaps is required.
The bound uses the original graph edge count. There is no
Ramsey-number dependence in this statement.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph
variable {n : ℕ} {H : Graph n}

def OrderedRule (H : Graph n) := SideSymmetric univ (edgeRule H)

theorem ordered_positive (s : OrderedRule H) (q : ¬cycleGraph 4 ⊑ H) :
    (∑ i, max (bias (edgeRule H) i) 0) ≤ 2 * Real.sqrt n + 6 := by
  simpa using cut_positive s (edge_square_free q) (edge_blind H)

theorem ordered_upper (h : H ≤ cube n) (s : OrderedRule H) (q : ¬cycleGraph 4 ⊑ H) :
    4 * (H.edgeSet.ncard : ℝ) ≤ ((n : ℝ) + 2 * Real.sqrt n + 6) * 2^n := by
  have v : (∑ i, bias (edgeRule H) i) ≤ 2 * Real.sqrt n + 6 := by
    simpa using cut_sum s (edge_square_free q) (edge_blind H)
  rw [← edge_identity h,mul_comm _ ((2 : ℝ)^n)]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem erdos_86_ordered (h : H ≤ cube n) (s : OrderedRule H)
    (e : ((n : ℝ) + 2 * Real.sqrt n + 6) * 2^n < 4 * (H.edgeSet.ncard : ℝ)) :
    cycleGraph 4 ⊑ H :=
  by_contra fun q => (ordered_upper h s q).not_gt e

theorem erdos_86_ordered_density {ε : ℝ} (hn : 0 < n)
    (t : Real.sqrt n + 3 < ε * n) (h : H ≤ cube n) (s : OrderedRule H)
    (e : (1/2 + ε) * n * 2^(n-1) ≤ (H.edgeSet.ncard : ℝ)) : cycleGraph 4 ⊑ H := by
  apply erdos_86_ordered h s
  have u : (2 : ℝ)^n = 2^(n-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel hn]
  rw [u]
  linarith only [e,mul_lt_mul_of_pos_right t (by positivity : (0 : ℝ) < 2^(n-1))]

#print axioms ordered_positive
#print axioms ordered_upper
#print axioms erdos_86_ordered_density
end Bounds86
