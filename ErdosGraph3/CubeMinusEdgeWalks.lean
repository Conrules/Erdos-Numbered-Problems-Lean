import ErdosGraph3.CubeMinusEdgeGreedy

/-!
# Identities for three-step walks

Count the walks first by their two endpoints and then
by the middle edge. We also record the contribution of
a vertex in both endpoint neighbourhoods.
-/

noncomputable section
namespace Bounds766.EdgeCube
open Finset SimpleGraph Bounds766.Squares
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}
  {x y z u v w a b c d i j k l p q r s : V} {A B S T U : Finset V}

variable [Fintype V]

def volume (G : SimpleGraph V) := ∑ x, D G x

def walks (G : SimpleGraph V) := ∑ a, ∑ b ∈ ns G a, D G a * D G b

lemma reverse_sum {M : Type*} [AddCommMonoid M] (G : SimpleGraph V) (f : V → V → M) :
    ∑ x, ∑ y ∈ ns G x, f x y = ∑ x, ∑ y ∈ ns G x, f y x := by
  simp only [ns,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [adj_comm]

lemma weighted (G : SimpleGraph V) (f : V → ℕ) :
    ∑ x, ∑ a ∈ ns G x, f a = ∑ a, D G a * f a := by
  rw [reverse_sum G (fun _ a => f a)]
  simp only [sum_const,smul_eq_mul,D]

lemma sum_joint (G : SimpleGraph V) (a : V) :
    ∑ y, #(joint G a y) = ∑ b ∈ ns G a, D G b := by
  have h := arcs_flip G univ (ns G a)
  have e (y : V) : into G y (ns G a) = joint G a y := by rw [joint_comm]; rfl
  simp only [arcs,e] at h
  simpa only [into,inter_univ,D] using h

lemma sum_link (G : SimpleGraph V) (x : V) :
    ∑ y, link G x y = ∑ a ∈ ns G x, ∑ b ∈ ns G a, D G b := by
  unfold link arcs
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_joint G a

theorem walk_sum (G : SimpleGraph V) : ∑ x, ∑ y, link G x y = walks G := by
  simp_rw [sum_link]
  rw [weighted G (fun a => ∑ b ∈ ns G a, D G b)]
  simp only [walks,Finset.mul_sum]

lemma triangle_row (G : SimpleGraph V) (x : V) :
    ∑ y, triangle G x y = ∑ a ∈ ns G x, D G a * #(joint G a x) := by
  have e (y : V) : joint G x y = (ns G x).filter (fun a => G.Adj y a) := by
    ext z
    simp
  simp only [triangle,arcs,e,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp_rw [G.adj_comm _ a]
  rw [← sum_filter,sum_const,smul_eq_mul]
  rfl

lemma triangle_total (G : SimpleGraph V) :
    ∑ x, ∑ y, triangle G x y = ∑ a, D G a * link G a a := by
  simp_rw [triangle_row]
  rw [reverse_sum G (fun x a => D G a * #(joint G a x))]
  apply sum_congr rfl
  intro a _
  rw [link,arcs,Finset.mul_sum]
  exact sum_congr rfl fun x _ => by rw [joint_comm]; rfl

#print axioms walk_sum
#print axioms triangle_total
end Bounds766.EdgeCube
