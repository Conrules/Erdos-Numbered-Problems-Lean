import ErdosGraph3.SevenCubeBudget

/-!
# The bipartite estimate for the punctured cube

With no triangles the extra summand is zero. Apply Cauchy–Schwarz
on each side and then add. The two sizes need not be equal.
-/

noncomputable section
namespace Bounds766.Seven
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a b c u v w x y z : V}

variable [Fintype V] {S T : Finset V}

lemma local_zero (b : G.IsBipartiteWith S T) (hx : x ∈ S) : localEdges G x = 0 := by
  apply sum_eq_zero
  intro y hy
  have hy' : y ∈ T := isBipartiteWith_neighborSet_subset b hx (mem_ns.mp hy)
  refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)
  intro z hz
  obtain ⟨p,q⟩ := mem_joint.mp hz
  exact Set.disjoint_left.mp b.disjoint (isBipartiteWith_neighborSet_subset b.symm hy' q)
    (isBipartiteWith_neighborSet_subset b hx p)

theorem cross_sq (no : ¬corner ⊑ G) (b : G.IsBipartiteWith S T) :
    (G.edgeSet.ncard:ℝ)^2 ≤ (#S:ℝ)*(2*(#T:ℝ)^2+3*G.edgeSet.ncard) := by
  have h : ∀ x ∈ S, ns G x ⊆ T := fun _ hx _ hy =>
    isBipartiteWith_neighborSet_subset b hx (mem_ns.mp hy)
  have d : ∑ x ∈ S, D G x = G.edgeSet.ncard := by
    simp_rw [degree_eq,isBipartiteWith_sum_degrees_eq_card_edges b]
    rw [← Set.ncard_coe_finset,coe_edgeFinset]
  have t := sum_bound no h
  rw [d,sum_eq_zero (f := localEdges G) (fun _ hx => local_zero b hx),add_zero] at t
  have s := sq_sum_le_card_mul_sum_sq (s := S) (f := D G)
  rw [d] at s
  exact_mod_cast s.trans (Nat.mul_le_mul_left _ t)

theorem bipartite_corner (no : ¬corner ⊑ G) (h : G.IsBipartite) :
    4*(G.edgeSet.ncard:ℝ)^2 ≤
      (Fintype.card V:ℝ)^3 + 6*Fintype.card V*G.edgeSet.ncard := by
  obtain ⟨S,b⟩ := bipartition h
  have t : (#S:ℝ) + #(Sᶜ) = Fintype.card V := by exact_mod_cast card_add_card_compl S
  have q : 4 * (#S:ℝ) * #(Sᶜ) ≤ (Fintype.card V:ℝ)^2 := by
    rw [← t]
    nlinarith [sq_nonneg ((#S:ℝ)-#(Sᶜ))]
  rw [← t] at q ⊢
  linarith only [cross_sq no b,cross_sq no b.symm,
    mul_le_mul_of_nonneg_right q (show 0 ≤ (#S:ℝ)+#(Sᶜ) by positivity)]

#print axioms cross_sq
#print axioms bipartite_corner
end Bounds766.Seven
