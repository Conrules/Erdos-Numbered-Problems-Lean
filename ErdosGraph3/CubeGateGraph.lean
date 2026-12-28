import ErdosGraph3.CubeGateGap

/-!
# The largest subgraph respecting a fixed tournament

The graph realized from the threshold is extremal among all
subgraphs respecting the prescribed orientation at each pair.
In odd dimensions the symmetric difference from this graph costs
at least one edge of deficit per n edits, giving uniqueness.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph
variable {V : Type*} [LinearOrder V] [Fintype V] {T : Tournament V} {f : Rules V}

namespace Tournament

theorem Respects.odd_bias (h : T.Respects f) (odd : Fintype.card V % 2 = 1) (i : V) :
    2 * err f T.optimal i ≤
      (Fintype.card V : ℝ) * (bias T.optimal i - bias f i) := by
  have t : err f T.optimal i ≤ T.distance f i := by
    apply (uniform V).mono
    intro x
    have e : 1 ≤ |(Fintype.card V : ℝ) - 2*T.deg i x| := by
      unfold deg
      rcases le_or_gt (2*(gates (T.out i) i x).card) (Fintype.card V) with u|u
      · exact le_trans (le_sub_iff_add_le.mpr (by exact_mod_cast (show
          1 + 2*(gates (T.out i) i x).card ≤ Fintype.card V by omega))) (le_abs_self _)
      · apply le_trans _ (neg_le_abs _)
        rw [neg_sub,le_sub_iff_add_le]
        exact_mod_cast (show 1+Fintype.card V ≤ 2*(gates (T.out i) i x).card by omega)
    exact le_mul_of_one_le_left (ind_nn _) e
  rw [T.gap,T.no_doubles h,sub_zero]
  exact mul_le_mul_of_nonneg_left (t.trans (le_add_of_nonneg_left (T.holes_nn f i))) (by norm_num)

variable {n : ℕ} {H : Graph n} (A : Tournament (Fin n))

def graph := realize A.optimal_blind

theorem sub : A.graph ≤ cube n := realize_sub _

theorem rule : edgeRule A.graph = A.optimal := realize_rule _

theorem free : ¬cycleGraph 4 ⊑ A.graph :=
  realize_free A.optimal_blind A.optimal_respects.free

theorem respects_graph : A.Respects (edgeRule A.graph) := A.rule.symm ▸ A.optimal_respects

theorem upper (h : H ≤ cube n) (a : A.Respects (edgeRule H)) :
    H.edgeSet.ncard ≤ A.graph.edgeSet.ncard := by
  have v := sum_le_sum (s := univ) (fun i _ => a.best i)
  rw [← A.rule] at v
  have w := mul_le_mul_of_nonneg_left (add_le_add_left v (n : ℝ))
    (by positivity : 0 ≤ (2 : ℝ)^n)
  have y : (H.edgeSet.ncard : ℝ) ≤ A.graph.edgeSet.ncard := by
    linarith only [w,edge_identity h,edge_identity A.sub]
  exact_mod_cast y

theorem odd_stability (odd : n % 2 = 1) (h : H ≤ cube n) (a : A.Respects (edgeRule H)) :
    edits H A.graph + n * H.edgeSet.ncard ≤ n * A.graph.edgeSet.ncard := by
  have e : Fintype.card (Fin n) % 2 = 1 := by simpa
  have v := sum_le_sum (s := univ) (fun i _ => a.odd_bias e i)
  rw [← A.rule,← mul_sum,← mul_sum,sum_sub_distrib,Fintype.card_fin] at v
  have w := mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ (2 : ℝ)^n)
  have y : (edits H A.graph : ℝ) + n * (H.edgeSet.ncard : ℝ) ≤
      (n : ℝ) * A.graph.edgeSet.ncard := by
    linear_combination w/4 - (edit_identity h A.sub)/2 +
      (n : ℝ)/4 * edge_identity A.sub - (n : ℝ)/4 * edge_identity h
  exact_mod_cast y

theorem unique_odd (odd : n % 2 = 1) (h : H ≤ cube n) (a : A.Respects (edgeRule H))
    (b : A.graph.edgeSet.ncard ≤ H.edgeSet.ncard) : H = A.graph := by
  have t := A.odd_stability odd h a
  have v := Nat.mul_le_mul_left n b
  have w : edits H A.graph = 0 := by omega
  unfold edits at w
  have u := Set.ncard_eq_zero (Set.toFinite _) |>.mp w
  have e : H.edgeSet = A.graph.edgeSet := by
    ext z
    have y : z ∉ (H.edgeSet \ A.graph.edgeSet) ∪ (A.graph.edgeSet \ H.edgeSet) := by
      rw [u]
      exact Set.notMem_empty _
    simp only [Set.mem_union,Set.mem_sdiff] at y
    tauto
  exact SimpleGraph.edgeSet_injective e

end Tournament

#print axioms Tournament.free
#print axioms Tournament.upper
#print axioms Tournament.odd_stability
#print axioms Tournament.unique_odd
end Bounds86
