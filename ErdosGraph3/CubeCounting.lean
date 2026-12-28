import ErdosGraph3.CubeAdjacency
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Set.Card

/-!
# Directional excess and the graph edge count

At each word, present directions biject with its neighbors.
The degree sum then gives the exact identity between the total
bias and the number of undirected edges used in Erdős problem 86.
-/

noncomputable section
namespace Bounds86
open Finset
open scoped Classical

open SimpleGraph
variable {n : ℕ} {H : Graph n}

theorem direction_card (h : H ≤ cube n) (x : Finset (Fin n)) :
    (univ.filter fun i => edgeRule H i x = 1).card = H.degree (vec n x) := by
  have e : (univ.filter fun i => edgeRule H i x = 1).image (fun i => vec n (toggle i x)) =
      H.neighborFinset (vec n x) := by
    ext v
    rw [mem_image,mem_neighborFinset]
    constructor
    · rintro ⟨i,u,rfl⟩
      exact edge_iff.mp (mem_filter.mp u).2
    · intro a
      obtain ⟨i,rfl⟩ := cube_adj_iff.mp (h a)
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,edge_iff.mpr a⟩,rfl⟩
  rw [← H.card_neighborFinset_eq_degree,← e,card_image_of_injective _ (toggle_injective x)]

theorem direction_sum (h : H ≤ cube n) (x : Finset (Fin n)) :
    ∑ i, sign (edgeRule H i x) = 2 * (H.degree (vec n x) : ℝ) - n := by
  have e (i : Fin n) : sign (edgeRule H i x) =
      2 * (if edgeRule H i x = 1 then (1 : ℝ) else 0) - 1 := by
    unfold sign
    split <;> norm_num
  simp only [e,sum_sub_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,mul_one,
    direction_card h x,card_univ,Fintype.card_fin]

theorem degree_sum (H : Graph n) :
    ∑ x, (H.degree (vec n x) : ℝ) = 2 * H.edgeSet.ncard := by
  rw [Equiv.sum_comp (vec n) (fun v => (H.degree v : ℝ)),← Nat.cast_sum,
    H.sum_degrees_eq_twice_card_edges,Set.ncard_eq_toFinset_card',Nat.cast_mul,Nat.cast_ofNat]
  rfl

theorem scale_mean (g : Finset (Fin n) → ℝ) :
    2^n * (uniform (Fin n)).E g = ∑ x, g x := by
  simp only [Bounds934.Law.E,uniform,Fintype.card_finset,Fintype.card_fin,
    Nat.cast_pow,Nat.cast_ofNat,← mul_sum,← mul_assoc]
  rw [mul_inv_cancel₀ (by positivity),one_mul]

theorem edge_identity (h : H ≤ cube n) :
    (2 : ℝ)^n * ((∑ i, bias (edgeRule H) i) + n) = 4 * H.edgeSet.ncard := by
  have e : ∑ i, bias (edgeRule H) i =
      (uniform (Fin n)).E (fun x => 2 * (H.degree (vec n x) : ℝ) - n) := by
    unfold bias
    rw [← mean_sum univ (fun i x => sign (edgeRule H i x))]
    exact (uniform (Fin n)).congr (direction_sum h)
  rw [e,(uniform (Fin n)).sub,(uniform (Fin n)).const,sub_add_cancel,scale_mean,
    ← mul_sum,degree_sum]
  linarith

#print axioms direction_card
#print axioms edge_identity
end Bounds86
