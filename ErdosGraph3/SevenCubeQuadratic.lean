import ErdosGraph3.SevenCubeLocal

/-!
# A one-parameter estimate in all graphs

Choose a positive real parameter z. Apply the local two-step
walk estimate with t = 2+2z and sum, then pass from the degree
second moment to the edge count.
-/

noncomputable section
namespace Bounds766.Seven
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a b c u v w x y z : V}

variable [Fintype V] {S T : Finset V}

lemma total_linear (no : ¬corner ⊑ G) (t : ℝ) :
    2*t*(∑ x, (localEdges G x:ℝ)) ≤ t^2*(2*G.edgeSet.ncard) +
      4*(∑ x, (D G x:ℝ)^2) := by
  have l := sum_le_sum (s := univ) fun x _ => local_linear no x t
  rw [← Finset.mul_sum,sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at l
  have d : ∑ x, (D G x:ℝ) = 2*G.edgeSet.ncard := by exact_mod_cast total_degree G
  rwa [d] at l

lemma total_quadratic (no : ¬corner ⊑ G) {z : ℝ} (hz : 0 ≤ z) :
    2*z*(∑ x, (D G x:ℝ)^2) ≤ (4*z+4)*(Fintype.card V:ℝ)^2 +
      (4*z^2+20*z+16)*G.edgeSet.ncard := by
  have h := sum_bound (S := univ) (T := univ) no (fun _ _ => subset_univ _)
  rw [card_univ,total_degree] at h
  have b : ∑ x, (D G x:ℝ)^2 ≤ 2*(Fintype.card V:ℝ)^2+
      3*(2*G.edgeSet.ncard)+(∑ x, (localEdges G x:ℝ)) := by exact_mod_cast h
  linarith only [total_linear no (2+2*z),
    mul_le_mul_of_nonneg_left b (show 0 ≤ 2+2*z by positivity)]

theorem corner_quadratic (no : ¬corner ⊑ G) {z : ℝ} (hz : 0 ≤ z) :
    8*z*(G.edgeSet.ncard:ℝ)^2 ≤ (4*z+4)*(Fintype.card V:ℝ)^3 +
      (4*z^2+20*z+16)*Fintype.card V*G.edgeSet.ncard := by
  have s := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun x => (D G x:ℝ))
  have d : ∑ x, (D G x:ℝ) = 2*G.edgeSet.ncard := by exact_mod_cast total_degree G
  rw [card_univ,d] at s
  linarith only [mul_le_mul_of_nonneg_left (total_quadratic no hz)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card V)),mul_le_mul_of_nonneg_left s hz]

#print axioms total_quadratic
#print axioms corner_quadratic
end Bounds766.Seven
