import ErdosGraph3.ShadowCliqueCenter

/-!
# Lower bound for mixed triangles via clique squares

Sum the centered clique form over all columns of W.
We can choose the centering value b independently of
the graph and the approximating matrix.
-/

noncomputable section
namespace Bounds1178.Cliques
open Finset SimpleGraph Bounds810 Filter Bounds1178.Blocks Bounds1178.Rows
open scoped Classical

variable {V : Type} [Fintype V] {G : SimpleGraph V}
  {H : Finset (Finset V)} {e f : Finset V} {h n : ℕ} {i x y : V}
  {W : V → V → ℝ} {s b δ ε : ℝ}

lemma total_centered (G : SimpleGraph V) (W : V → V → ℝ) (s b : ℝ) :
    ∑ z, form G s (fun x => W x z - b) =
    s * mixed G W W + second G W - 2*(s+1)*b*first G W +
      (s+1)*b^2*Energy.order V*total G := by
  simp only [centered,sum_add_distrib,sum_sub_distrib,← mul_sum,
    sum_const,nsmul_eq_mul,card_univ]
  have a : ∑ z, ∑ p ∈ pairs G, W p.1 z * W p.2 z = mixed G W W := by
    rw [sum_comm,pair_product]
  have c : ∑ z, ∑ p ∈ pairs G, (W p.1 z)^2 = second G W := by
    rw [sum_comm]
    exact sum_left G (fun x => ∑ z, (W x z)^2)
  have d : ∑ z, ∑ p ∈ pairs G, W p.1 z = first G W := by
    rw [sum_comm]
    exact sum_left G (fun x => ∑ z, W x z)
  rw [a,c,d]
  unfold Energy.order
  ring

theorem lower (a : Shape H h) (k : Linear H h) (W : V → V → ℝ) (b : ℝ) :
    2*(side h+1)*b*first (graph H) W -
      (side h+1)*b^2*Energy.order V*total (graph H) ≤
    side h * mixed (graph H) W W + second (graph H) W := by
  have t := sum_nonneg (s := univ) fun z _ => positive a k (fun x => W x z - b)
  rw [total_centered] at t
  linarith only [t]

#print axioms total_centered
#print axioms lower
end Bounds1178.Cliques
