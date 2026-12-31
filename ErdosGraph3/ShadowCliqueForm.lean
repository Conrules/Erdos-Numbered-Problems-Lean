import ErdosGraph3.ShadowUniformUpper
import ErdosGraph3.ShadowRowsEstimates

/-!
# The quadratic form of a shadow decomposed into cliques

If the ordered adjacency matrix is A and the degree matrix
is D, then (r−1)A + D is positive semidefinite. The proof
is a direct sum of one square per hyperedge.
-/

noncomputable section
namespace Bounds1178.Cliques
open Finset SimpleGraph Bounds810 Filter Bounds1178.Blocks Bounds1178.Rows
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {H : Finset (Finset V)} {e f : Finset V} {h n : ℕ} {i x y : V}
  {W : V → V → ℝ} {s b δ ε : ℝ}

def side (h : ℕ) : ℝ := (h:ℝ)+1

lemma side_pos (h : ℕ) : 0 < side h := by unfold side; positivity

omit [Fintype V] in
lemma split_pairs (e : Finset V) (f : V × V → ℝ) :
    (∑ p ∈ e.offDiag, f p) + ∑ x ∈ e, f (x,x) = ∑ x ∈ e, ∑ y ∈ e, f (x,y) := by
  rw [← sum_diag,add_comm,← sum_union (disjoint_diag_offDiag e),diag_union_offDiag,sum_product]

omit [Fintype V] in
lemma one_clique (p : #e = h+2) (v : V → ℝ) :
    ∑ a ∈ e.offDiag, (side h * (v a.1 * v a.2) + (v a.1)^2) =
      side h * (∑ x ∈ e, v x)^2 := by
  have t := split_pairs e (fun a => v a.1 * v a.2)
  simp only [← mul_sum,← sum_mul,← sq] at t
  have u := split_pairs e (fun a => (v a.1)^2)
  simp only [sum_const,nsmul_eq_mul,← mul_sum,p] at u
  push_cast at u
  rw [sum_add_distrib,← mul_sum]
  unfold side
  linarith only [congrArg (fun w => ((h:ℝ)+1)*w) t,u]

def form (G : SimpleGraph V) (s : ℝ) (v : V → ℝ) :=
  ∑ p ∈ cells G.Adj univ univ, (s * (v p.1 * v p.2) + (v p.1)^2)

theorem positive (a : Shape H h) (k : Linear H h) (v : V → ℝ) :
    0 ≤ form (graph H) (side h) v := by
  rw [form,covered_pairs,sum_biUnion (disjoint_cells a k)]
  refine sum_nonneg fun e p => ?_
  rw [one_clique (a.size p)]
  exact mul_nonneg (side_pos h).le (sq_nonneg _)

#print axioms split_pairs
#print axioms one_clique
#print axioms positive
end Bounds1178.Cliques
