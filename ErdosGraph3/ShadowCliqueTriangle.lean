import ErdosGraph3.ShadowCliqueLinks

/-!
# Splitting the ordered triangle count at a vertex

Count the ordered adjacent pairs in each neighbourhood
and split both coordinates into the blocks of its link.
-/

noncomputable section
namespace Bounds1178.Cliques
open Finset SimpleGraph Bounds810 Filter Bounds1178.Blocks Bounds1178.Rows
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {H : Finset (Finset V)} {e f : Finset V} {h n : ℕ} {i x y : V}
  {W : V → V → ℝ} {s b δ ε : ℝ}

omit [Fintype V] in
lemma unit_triple (G : SimpleGraph V) (x y z : V) :
    unitAt G.Adj x y * (unitAt G.Adj x z * unitAt G.Adj y z) =
      if G.Adj z x then (if G.Adj z y then unitAt G.Adj x y else 0) else 0 := by
  simp only [unitAt,G.adj_comm x z,G.adj_comm y z]
  split_ifs <;> simp

lemma triangle_count (G : SimpleGraph V) :
    triangles G = ∑ i, weight G.Adj (nbd G i) (nbd G i) := by
  have v (i : V) : weight G.Adj (nbd G i) (nbd G i) =
      ∑ x, ∑ y, unitAt G.Adj x y * (unitAt G.Adj x i * unitAt G.Adj y i) := by
    rw [weight_sum,nbd,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [degreeIn,sum_filter]
    simp only [unit_triple]
    split <;> simp
  simp_rw [v]
  unfold triangles mixed
  rw [sum_comm (s := univ) (f := fun i x =>
    ∑ y, unitAt G.Adj x y * (unitAt G.Adj x i * unitAt G.Adj y i))]
  exact sum_congr rfl fun x _ => by simp_rw [mul_sum]; rw [sum_comm]

lemma link_weight (a : Shape H h) (k : Linear H h) (i : V) :
    weight (graph H).Adj (nbd (graph H) i) (nbd (graph H) i) =
      ∑ e ∈ links H i, ∑ f ∈ links H i, weight (graph H).Adj (part i e) (part i f) := by
  have u (A : Finset V) : weight (graph H).Adj A (nbd (graph H) i) =
      ∑ f ∈ links H i, weight (graph H).Adj A (part i f) := by
    simp only [weight_sum,pieces,degreeIn,sum_biUnion (disjoint_parts a k i)]
    rw [sum_comm]
  rw [u]
  have w (f : Finset V) : weight (graph H).Adj (nbd (graph H) i) (part i f) =
      ∑ e ∈ links H i, weight (graph H).Adj (part i e) (part i f) := by
    simp only [weight_sum,pieces,sum_biUnion (disjoint_parts a k i)]
  simp_rw [w]
  rw [sum_comm]

#print axioms triangle_count
#print axioms link_weight
end Bounds1178.Cliques
