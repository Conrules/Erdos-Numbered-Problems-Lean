import ErdosGraph3.CubeMinusEdgeInduce

/-!
# The cost of deleting vertices of very high degree

At each vertex count its neighbours of degree at least
n/1024. The square of this count, multiplied by n/1024,
is bounded by the corresponding row of the walk sum.
A tangent to the square gives a bound of 232 n^(5/4)
on the sum of degrees in the deleted set.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

variable [Fintype V]

open Real
variable {d t m C E L N R : ℝ}

variable {X Y : ℝ}

lemma heavy_row (G : SimpleGraph V) (x : V)
    (h : ∀ z ∈ U, Fintype.card V ≤ 1024*D G z) :
    Fintype.card V * (#(into G x U))^2 ≤ 1024*∑ z ∈ ns G x, D G x*D G z := by
  have i := sum_le_sum (s := into G x U) fun z hz => h z (mem_into.mp hz).2
  rw [sum_const,smul_eq_mul,← Finset.mul_sum] at i
  have s : ∑ z ∈ into G x U, D G z ≤ ∑ z ∈ ns G x, D G z :=
    sum_le_sum_of_subset inter_subset_left
  have m := Nat.mul_le_mul (into_degree G x U) (i.trans (Nat.mul_le_mul_left 1024 s))
  rw [← Finset.mul_sum]
  linarith only [m]

lemma heavy_budget (G : SimpleGraph V)
    (h : ∀ z ∈ U, Fintype.card V ≤ 1024*D G z) :
    Fintype.card V * ∑ x, (#(into G x U))^2 ≤ 1024*walks G := by
  unfold walks
  rw [Finset.mul_sum,Finset.mul_sum]
  exact sum_le_sum fun x _ => heavy_row G x h

lemma heavy_walks (no : ¬cutCube ⊑ G) :
    (walks G:ℝ) ≤ 52*(Fintype.card V:ℝ)^2*√(Fintype.card V) := by
  have w : (walks G:ℝ) ≤ 13*Fintype.card V*(volume G:ℝ) := by exact_mod_cast rough no
  have s := mul_le_mul_of_nonneg_left (volume_rough no)
    (show 0 ≤ 13*(Fintype.card V:ℝ) by positivity)
  linarith only [w,s]

lemma heavy_squares (no : ¬cutCube ⊑ G)
    (h : ∀ z ∈ U, Fintype.card V ≤ 1024*D G z) (p : 0 < (Fintype.card V:ℝ)) :
    ∑ x, (#(into G x U):ℝ)^2 ≤ 53248*Fintype.card V*√(Fintype.card V) := by
  have b : (Fintype.card V:ℝ) * ∑ x, (#(into G x U):ℝ)^2 ≤ 1024*(walks G:ℝ) := by
    exact_mod_cast heavy_budget G h
  apply le_of_mul_le_mul_left _ p
  linarith only [b,heavy_walks no]

theorem heavy_cost (no : ¬cutCube ⊑ G)
    (h : ∀ z ∈ U, Fintype.card V ≤ 1024*D G z)
    (p : 0 < (Fintype.card V:ℝ)) (y : 0 < Y) (hy : Y^2 = √(Fintype.card V)) :
    (arcs G univ U:ℝ) ≤ 232*Fintype.card V*Y := by
  have f (x : V) : 512*Y*(#(into G x U):ℝ) ≤ (#(into G x U):ℝ)^2 + 65536*Y^2 := by
    linarith only [sq_nonneg ((#(into G x U):ℝ) - 256*Y)]
  have s := sum_le_sum (s := univ) fun x _ => f x
  rw [← Finset.mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_univ] at s
  rw [arcs,Nat.cast_sum]
  apply le_of_mul_le_mul_left _ y
  have t := heavy_squares no h p
  rw [← hy] at t
  linarith only [s,t]

#print axioms heavy_budget
#print axioms heavy_squares
#print axioms heavy_cost
end Bounds766.EdgeCube
