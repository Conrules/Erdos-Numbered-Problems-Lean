import ErdosGraph3.SquaresWeight
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Summing the single marks

Since solo G x y excludes solo G y x, the sum of M is at
most the number of edges. The sum of D counts each edge
twice. The resulting bound on the total weight needs no
forbidden subgraph assumption.
-/

noncomputable section
namespace Bounds766.Squares
open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {x y z u v w a b d : V}

variable [Fintype V]

variable {S T U : Finset V}

lemma degree_eq (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    D G x = G.degree x := by
  rw [← card_neighborFinset_eq_degree]
  unfold D
  congr 1
  ext z
  rw [mem_ns,mem_neighborFinset]

lemma total_degree (G : SimpleGraph V) : ∑ x, D G x = 2 * G.edgeSet.ncard := by
  simp_rw [degree_eq, sum_degrees_eq_twice_card_edges]
  rw [← Set.ncard_coe_finset, coe_edgeFinset]

lemma cross (G : SimpleGraph V) (x y : V) :
    lone G x y + lone G y x ≤ if G.Adj x y then 1 else 0 := by
  by_cases h : solo G x y
  · obtain ⟨w,p⟩ := h.1
    have t : ¬solo G y x := fun r => h.2 r.1
    simp [lone,h,t,p.xy]
  by_cases t : solo G y x
  · obtain ⟨w,p⟩ := t.1
    simp [lone,h,t,p.xy.symm]
  simp [lone,h,t]

lemma row (G : SimpleGraph V) (x : V) : M G x = ∑ y, lone G x y := by
  apply sum_subset (subset_univ _)
  intro y _ h
  unfold lone
  refine if_neg fun r => ?_
  obtain ⟨w,p⟩ := r.1
  exact h (mem_ns.mpr p.xy)

lemma total_marks (G : SimpleGraph V) : ∑ x, M G x ≤ G.edgeSet.ncard := by
  have e (x : V) : ∑ y, (if G.Adj x y then 1 else 0) = D G x := by
    rw [← sum_filter, sum_const,smul_eq_mul,mul_one]
    rfl
  have t := sum_le_sum (s := univ) fun x _ => sum_le_sum (s := univ) fun y _ => cross G x y
  simp only [e,sum_add_distrib] at t
  rw [sum_comm (f := fun x y => lone G y x)] at t
  simp only [← row,total_degree] at t
  omega

theorem total_weight (G : SimpleGraph V) :
    factor * G.edgeSet.ncard ≤ ∑ x, W G x := by
  have tm : ∑ x, (M G x:ℝ) ≤ G.edgeSet.ncard := by exact_mod_cast total_marks G
  have td : ∑ x, (D G x:ℝ) = 2 * G.edgeSet.ncard := by exact_mod_cast total_degree G
  unfold W factor
  rw [sum_sub_distrib,← Finset.mul_sum,td]
  linarith only [mul_le_mul_of_nonneg_left tm c_small.1.le]

theorem weight_sq (G : SimpleGraph V) :
    factor^2 * (G.edgeSet.ncard:ℝ)^2 ≤ (∑ x, W G x)^2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans factor_gt.le) (Nat.cast_nonneg _))
    (total_weight G) 2

#print axioms total_degree
#print axioms total_marks
#print axioms total_weight
#print axioms weight_sq
end Bounds766.Squares
