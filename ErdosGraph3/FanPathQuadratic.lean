import ErdosGraph3.FanPathEnergy
import ErdosGraph3.SquaresQuadratic

/-!
# Finite bounds after trimming

Use Cauchy–Schwarz once over the whole graph and once
on each shore of a bipartite graph. The edge coefficient
comes from the total mass contributed by its two ends.
-/

noncomputable section
namespace Bounds766.Fan
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  {x y z u v w a b c d i j : V} {t q : ℕ} {S R : Finset V}

variable {T : Finset V}

lemma reverse_total (G : SimpleGraph V) (t : ℕ) :
    ∑ x, ∑ y ∈ ns G x, weight G t y x = ∑ x, mass G t x := by
  simp only [mass,ns,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [adj_comm]

lemma total_rate (G : SimpleGraph V) (t : ℕ) :
    rate*G.edgeSet.ncard ≤ ∑ x, mass G t x := by
  have w := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := ns G x) fun y _ => edge_rate G t x y
  simp only [sum_const,nsmul_eq_mul,sum_add_distrib,← Finset.sum_mul] at w
  rw [reverse_total] at w
  have p : ∑ x, (#(ns G x):ℝ) = 2*G.edgeSet.ncard := by
    exact_mod_cast (show ∑ x, #(ns G x) = 2*G.edgeSet.ncard from total_degree G)
  rw [p] at w
  unfold mass at *
  linarith only [w]

lemma weight_sq (G : SimpleGraph V) (t : ℕ) :
    rate^2*(G.edgeSet.ncard:ℝ)^2 ≤ (∑ x, mass G t x)^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg rate_pos.le (Nat.cast_nonneg _)) (total_rate G t) _

theorem quadratic (tid : Tidy G t) (no : ¬fan ⊑ G) :
    rate^2 * (G.edgeSet.ncard:ℝ)^2 ≤
      12*(Fintype.card V:ℝ)^3 + 1584*t*Fintype.card V*G.edgeSet.ncard := by
  have h := energy (U := univ) (T := univ) tid no (fun _ _ => subset_univ _)
  have d : ∑ x, (D G x:ℝ) = 2*G.edgeSet.ncard := by exact_mod_cast total_degree G
  rw [card_univ,d] at h
  exact (weight_sq G t).trans (h.trans_eq (by ring))

lemma side (tid : Tidy G t) (no : ¬fan ⊑ G) (b : G.IsBipartiteWith S T) :
    (∑ x ∈ S, mass G t x)^2 ≤ (#S:ℝ)*(12*(#T:ℝ)^2 + 792*t*G.edgeSet.ncard) := by
  have g : ∀ x ∈ S, ns G x ⊆ T := fun _ hx _ hy =>
    isBipartiteWith_neighborSet_subset b hx (mem_ns.mp hy)
  have d : ∑ x ∈ S, D G x = G.edgeSet.ncard := by
    simp_rw [degree_eq,isBipartiteWith_sum_degrees_eq_card_edges b]
    rw [← Set.ncard_coe_finset,coe_edgeFinset]
  have u : ∑ x ∈ S, (D G x:ℝ) = G.edgeSet.ncard := by exact_mod_cast d
  rw [← u]
  exact energy tid no g

theorem split_sq (tid : Tidy G t) (no : ¬fan ⊑ G) (b : G.IsBipartiteWith S (Sᶜ : Finset V)) :
    rate^2 * (G.edgeSet.ncard:ℝ)^2 ≤
      24 * (#S:ℝ) * #(Sᶜ) * Fintype.card V + 1584*t * Fintype.card V * G.edgeSet.ncard := by
  have m : (#S:ℝ) + #(Sᶜ) = Fintype.card V := by exact_mod_cast card_add_card_compl S
  refine (weight_sq G t).trans ?_
  rw [← sum_add_sum_compl S,← m]
  have r := side tid no b
  have q := side tid no b.symm
  linarith only [r,q,sq_nonneg ((∑ x ∈ S, mass G t x) - ∑ x ∈ Sᶜ, mass G t x)]

theorem bipartite_sq (tid : Tidy G t) (no : ¬fan ⊑ G) (h : G.IsBipartite) :
    rate^2 * (G.edgeSet.ncard:ℝ)^2 ≤
      6*(Fintype.card V:ℝ)^3 + 1584*t * Fintype.card V * G.edgeSet.ncard := by
  obtain ⟨S,b⟩ := bipartition h
  have m : (#S:ℝ) + #(Sᶜ) = Fintype.card V := by exact_mod_cast card_add_card_compl S
  refine (split_sq tid no b).trans (add_le_add_left ?_ _)
  have q : 4 * (#S:ℝ) * #(Sᶜ) ≤ (Fintype.card V:ℝ)^2 := by
    rw [← m]
    nlinarith [sq_nonneg ((#S:ℝ)-#(Sᶜ))]
  linarith only [mul_le_mul_of_nonneg_right q (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

#print axioms total_rate
#print axioms quadratic
#print axioms split_sq
#print axioms bipartite_sq
end Bounds766.Fan
