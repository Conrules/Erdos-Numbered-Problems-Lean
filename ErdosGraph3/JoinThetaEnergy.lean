import ErdosGraph3.JoinThetaTrace

/-!
# Three moment comparisons for the host graph

The counts include both orientations of every edge. They
do not use a bipartite subgraph, a degree cutoff or a
regularity hypothesis on the host.
-/

noncomputable section
namespace Bounds766.Join
open Finset SimpleGraph Bounds766.Squares Bounds766.Theta
open scoped Classical

lemma nat_cube_sum {ι : Type*} {S : Finset ι} {f a b c : ι → ℕ}
    (h : ∀ i ∈ S, f i ^ 3 ≤ a i * b i * c i) :
    (∑ i ∈ S, f i)^3 ≤ (∑ i ∈ S, a i)*(∑ i ∈ S, b i)*(∑ i ∈ S, c i) := by
  have z := cube_sum (S := S) (f := fun i => (f i:ℝ)) (a := fun i => (a i:ℝ))
    (b := fun i => (b i:ℝ)) (c := fun i => (c i:ℝ)) (fun _ _ => by positivity)
    (fun _ _ => by positivity) (fun _ _ => by positivity) (fun _ _ => by positivity)
    (fun i hi => by exact_mod_cast h i hi)
  exact_mod_cast z

lemma count_sq {ι : Type*} (S : Finset ι) (a : ι → ℕ) :
    (∑ i ∈ S, a i)^2 ≤ #S * ∑ i ∈ S, a i ^ 2 := by
  simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℕ)) a

variable {V : Type*} {G J : SimpleGraph V} {x y u v i j : V}
  {t n k l m s : ℕ} {A B U W : Finset V}

variable [Fintype V]

def products (G : SimpleGraph V) := ∑ p ∈ arcs G, D G p.1*D G p.2

lemma first_sq (G : SimpleGraph V) :
    (2*G.edgeSet.ncard)^2 ≤ Fintype.card V * second G := by
  simpa only [second,total_degree,card_univ] using count_sq univ (D G)

lemma second_sq (G : SimpleGraph V) :
    second G ^ 2 ≤ (Fintype.card V)^2 * fourth G := by
  have e := count_sq (univ ×ˢ univ) (fun p : V × V => #(joint G p.1 p.2))
  simpa only [second,fourth,sum_product,Fork.sum_joint,card_product,card_univ,← sq] using e

lemma products_sq (G : SimpleGraph V) :
    products G ^ 2 ≤ Fintype.card V * second G * fourth G := by
  have h := sum_mul_sq_le_sq_mul_sq (univ ×ˢ univ) (fun p : V × V => D G p.1)
    (fun p => #(joint G p.2 p.1))
  have t : (∑ b, ∑ x, #(joint G x b)^2) = fourth G := sum_comm
  have s : (∑ b, ∑ _ : V, D G b ^ 2) = Fintype.card V * second G := by
    simp only [second,sum_const,card_univ,smul_eq_mul,Finset.mul_sum]
  rw [products,edge_products]
  simpa only [sum_product,s,t] using h

lemma arc_fourth (G : SimpleGraph V) :
    ∑ p ∈ arcs G, #(joint G p.1 p.2)^2 ≤ fourth G := by
  rw [arcs,box_total G (fun x y => #(joint G x y)^2)]
  exact sum_le_sum fun _ _ => sum_le_sum_of_subset (subset_univ _)

#print axioms nat_cube_sum
#print axioms first_sq
#print axioms second_sq
#print axioms products_sq
end Bounds766.Join
