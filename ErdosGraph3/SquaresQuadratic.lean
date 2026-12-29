import ErdosGraph3.SquaresSum
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Two finite bounds for the two-square book

In the bipartite case the two Cauchy–Schwarz inequalities
use the two sides separately. Adding their squared estimates
keeps the same linear error for unequal sides.
-/

noncomputable section
namespace Bounds766.Squares
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z u v w a b d : V}

variable [Fintype V]

variable {S T U : Finset V}

theorem quadratic (no : ¬book ⊑ G) :
    factor^2 * (G.edgeSet.ncard:ℝ)^2 ≤
      (Fintype.card V:ℝ)^3 + 38 * Fintype.card V * G.edgeSet.ncard := by
  have h := total_sq (U := univ) (T := univ) (intersects no) (fun _ _ => subset_univ _)
  have d : ∑ x, (D G x:ℝ) = 2*G.edgeSet.ncard := by exact_mod_cast total_degree G
  rw [card_univ,d] at h
  exact (weight_sq G).trans (h.trans_eq (by ring))

lemma bipartition (h : G.IsBipartite) : ∃ S : Finset V, G.IsBipartiteWith S (Sᶜ : Finset V) := by
  obtain ⟨s,t,r⟩ := h.exists_isBipartiteWith
  refine ⟨s.toFinset,?_⟩
  rw [coe_compl, Set.coe_toFinset]
  refine ⟨disjoint_compl_right,?_⟩
  intro x y xy
  have v : t ⊆ sᶜ := fun _ p w => Set.disjoint_left.mp r.disjoint w p
  exact (r.mem_of_adj xy).imp (fun ⟨a,b⟩ => ⟨a,v b⟩) (fun ⟨a,b⟩ => ⟨v a,b⟩)

lemma left_sq (h : Intersects G) (b : G.IsBipartiteWith S T) :
    (∑ x ∈ S, W G x)^2 ≤ (#S:ℝ)*((#T:ℝ)^2 + 19*G.edgeSet.ncard) := by
  have t : ∀ x ∈ S, ns G x ⊆ T := fun _ hx _ hy =>
    isBipartiteWith_neighborSet_subset b hx (mem_ns.mp hy)
  have d : ∑ x ∈ S, D G x = G.edgeSet.ncard := by
    simp_rw [degree_eq,isBipartiteWith_sum_degrees_eq_card_edges b]
    rw [← Set.ncard_coe_finset,coe_edgeFinset]
  have u : ∑ x ∈ S, (D G x:ℝ) = G.edgeSet.ncard := by exact_mod_cast d
  rw [← u]
  exact total_sq h t

theorem split_sq (no : ¬book ⊑ G) (b : G.IsBipartiteWith S (Sᶜ : Finset V)) :
    factor^2 * (G.edgeSet.ncard:ℝ)^2 ≤
      2 * (#S:ℝ) * #(Sᶜ) * Fintype.card V + 38 * Fintype.card V * G.edgeSet.ncard := by
  have t : (#S:ℝ) + #(Sᶜ) = Fintype.card V := by exact_mod_cast card_add_card_compl S
  refine (weight_sq G).trans ?_
  rw [← sum_add_sum_compl S,← t]
  have r := left_sq (intersects no) b
  have q := left_sq (intersects no) b.symm
  nlinarith only [r,q,sq_nonneg ((∑ x ∈ S, W G x) - ∑ x ∈ Sᶜ, W G x)]

theorem bipartite_sq (no : ¬book ⊑ G) (h : G.IsBipartite) :
    factor^2 * (G.edgeSet.ncard:ℝ)^2 ≤
      (Fintype.card V:ℝ)^3/2 + 38 * Fintype.card V * G.edgeSet.ncard := by
  obtain ⟨S,b⟩ := bipartition h
  have t : (#S:ℝ) + #(Sᶜ) = Fintype.card V := by exact_mod_cast card_add_card_compl S
  refine (split_sq no b).trans (add_le_add_left ?_ _)
  have q : 4 * (#S:ℝ) * #(Sᶜ) ≤ (Fintype.card V:ℝ)^2 := by
    rw [← t]
    nlinarith [sq_nonneg ((#S:ℝ)-#(Sᶜ))]
  linarith only [mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

#print axioms quadratic
#print axioms split_sq
#print axioms bipartite_sq
end Bounds766.Squares
