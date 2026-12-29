import ErdosGraph3.SevenCubeRatios
import ErdosGraph3.SquaresTotal

/-!
# A budget for the square of a degree

The only extra payment for a general graph is for edges
inside the neighbourhood. These vanish in triangle-free graphs.
-/

noncomputable section
namespace Bounds766.Seven
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {a b c u v w x y z : V}

variable [Fintype V] {S T : Finset V}

lemma cost (hz : z ∈ ns G x) (y : V) :
    2 ≤ price G y z + (if z ∈ high G x y then 1 else 0) +
      (if z ∈ seen G x y then 1 else 0) + (if G.Adj y z then 1 else 0) +
      (if y = z then 2 else 0) := by
  by_cases eq : y = z
  · rw [if_pos eq]
    omega
  rw [if_neg eq]
  unfold price
  rw [if_neg eq]
  split
  · omega
  next h =>
    have s : z ∈ seen G x y := mem_filter.mpr ⟨hz,eq,by omega⟩
    rw [if_pos s]
    split
    · omega
    next h' =>
      by_cases e : G.Adj y z
      · rw [if_pos e]
        omega
      have t : z ∈ high G x y := mem_filter.mpr ⟨hz,eq,e,by omega⟩
      rw [if_pos t]
      omega

omit [Fintype V] in
lemma count_part (h : S ⊆ T) : (∑ z ∈ T, if z ∈ S then 1 else 0) = #S := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr h]
  simp

lemma count_joint (G : SimpleGraph V) (x y : V) :
    (∑ z ∈ ns G x, if G.Adj y z then 1 else 0) = #(joint G x y) := by
  have e : (ns G x).filter (G.Adj y) = joint G x y := by ext; simp
  rw [← sum_filter,e]
  simp

def localEdges (G : SimpleGraph V) (x : V) := ∑ y ∈ ns G x, #(joint G x y)

theorem centre_bound (no : ¬corner ⊑ G) (x : V) :
    (D G x)^2 ≤ charge G x + 3*D G x + localEdges G x := by
  have t := sum_le_sum (s := ns G x) fun y _ =>
    sum_le_sum (s := ns G x) fun _z hz => cost hz y
  have f (y : V) : high G x y ⊆ ns G x := filter_subset ..
  have r (y : V) : seen G x y ⊆ ns G x := filter_subset ..
  simp only [sum_add_distrib,diagonal,count_part (f _),count_part (r _),count_joint] at t
  have q : ∑ _y ∈ ns G x, ∑ _z ∈ ns G x, 2 = 2*(D G x)^2 := by
    simp only [sum_const,smul_eq_mul,D]
    ring
  rw [q] at t
  have l := link_budget no x
  rw [Nat.mul_add,mul_one,← sq] at l
  unfold localEdges charge
  omega

theorem sum_bound (no : ¬corner ⊑ G) (h : ∀ x ∈ S, ns G x ⊆ T) :
    (∑ x ∈ S, (D G x)^2) ≤
      2*(#T)^2+3*(∑ x ∈ S, D G x)+(∑ x ∈ S, localEdges G x) := by
  have b := sum_le_sum (s := S) fun x _ => centre_bound no x
  rw [sum_add_distrib,sum_add_distrib,← Finset.mul_sum] at b
  have := paid_bound h
  omega

#print axioms centre_bound
#print axioms sum_bound
end Bounds766.Seven
